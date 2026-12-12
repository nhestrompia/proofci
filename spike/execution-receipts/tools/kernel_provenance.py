#!/usr/bin/env python3
import hashlib
import io
import json
import os
import struct
import tarfile
import tomllib
from pathlib import Path


class ProvenanceError(RuntimeError):
    pass


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def load_kernel_provenance(spike_root):
    path = Path(spike_root) / 'evidence/risc0-zkos-v1compat.provenance.json'
    try:
        return json.loads(path.read_text())
    except Exception as exc:
        raise ProvenanceError(f'read kernel provenance manifest {path}: {exc}') from exc


def validate_kernel_lock(spike_root, provenance):
    lock_path = Path(spike_root) / 'guest/Cargo.lock'
    try:
        lock = tomllib.loads(lock_path.read_text())
    except Exception as exc:
        raise ProvenanceError(f'read guest Cargo lockfile {lock_path}: {exc}') from exc
    matches = [p for p in lock.get('package', []) if p.get('name') == provenance['crate']]
    if len(matches) != 1:
        raise ProvenanceError(f'guest Cargo lockfile contains {len(matches)} entries for {provenance["crate"]}; expected exactly one')
    locked = matches[0]
    expected = {
        'version': provenance['version'],
        'source': provenance['crate_source'],
        'checksum': provenance['archive_sha256'],
    }
    for key, want in expected.items():
        got = locked.get(key)
        if got != want:
            raise ProvenanceError(f'guest Cargo lockfile {provenance["crate"]} {key} mismatch: expected {want}, got {got}')
    return locked


def read_crate_archive(provenance):
    filename = f'{provenance["crate"]}-{provenance["version"]}.crate'
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    matches = sorted(cargo_home.glob(f'registry/cache/*/{filename}'))
    if not matches:
        raise ProvenanceError(
            f'crate archive {filename} is not in the Cargo registry cache; '
            'run cargo +risc0 fetch --locked in guest/ first'
        )
    return matches[0].read_bytes(), 'cargo registry cache'


def verify_elf32_riscv(data, label):
    if len(data) < 52 or data[:4] != b'\x7fELF':
        raise ProvenanceError(f'{label} is not an ELF binary')
    if data[4] != 1 or data[5] != 1 or data[6] != 1:
        raise ProvenanceError(f'{label} is not a 32-bit little-endian ELF version 1 binary')
    machine, = struct.unpack_from('<H', data, 18)
    if machine != 243:
        raise ProvenanceError(f'{label} ELF machine mismatch: expected RISC-V (243), got {machine}')


def verify_kernel_bytes(kernel, provenance):
    want_size = int(provenance['kernel_size_bytes'])
    if len(kernel) != want_size:
        raise ProvenanceError(f'kernel size mismatch: expected {want_size} bytes, got {len(kernel)}')
    digest = sha256_bytes(kernel)
    if digest != provenance['kernel_sha256']:
        raise ProvenanceError(f'kernel SHA-256 mismatch: expected {provenance["kernel_sha256"]}, got {digest}')
    verify_elf32_riscv(kernel, 'risc0-zkos-v1compat kernel')


def extract_kernel_from_archive(archive, provenance):
    archive_digest = sha256_bytes(archive)
    if archive_digest != provenance['archive_sha256']:
        raise ProvenanceError(
            f'{provenance["crate"]} crate archive SHA-256 mismatch: expected {provenance["archive_sha256"]}, got {archive_digest}'
        )
    member_name = provenance['kernel_member']
    try:
        with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tf:
            members = [m for m in tf.getmembers() if m.name == member_name]
            if len(members) != 1 or not members[0].isfile():
                raise ProvenanceError(f'crate archive does not contain exactly one regular file {member_name}')
            extracted = tf.extractfile(members[0])
            if extracted is None:
                raise ProvenanceError(f'crate archive member {member_name} cannot be read')
            kernel = extracted.read()
    except tarfile.TarError as exc:
        raise ProvenanceError(f'crate archive is not a readable gzip tar archive: {exc}') from exc
    verify_kernel_bytes(kernel, provenance)
    return kernel


def canonical_kernel(spike_root):
    provenance = load_kernel_provenance(spike_root)
    validate_kernel_lock(spike_root, provenance)
    archive, origin = read_crate_archive(provenance)
    kernel = extract_kernel_from_archive(archive, provenance)
    metadata = dict(provenance)
    metadata['archive_origin'] = origin
    metadata['lockfile'] = 'guest/Cargo.lock'
    return kernel, metadata
