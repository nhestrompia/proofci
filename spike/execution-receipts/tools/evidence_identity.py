#!/usr/bin/env python3
import hashlib
import struct
from pathlib import Path

ACTION_REF = 'nhestrompia/proofci@c6820b0ea57ae553edd53a35c52b1ee18211a905'
IMAGE = 'ghcr.io/nhestrompia/proofci-toolchain@sha256:a9244188c54bcf9244c52e52c6ca6316f88e602d68a29a80e66fd79959d1bc77'
BASE_COMMIT = '16887987c2becb9feac05025b982c7edf8230afb'
HEAD_COMMIT = '2ebaa3a4958822d829bc0ee096b4cc4a66f4b342'
EVIDENCE_SCOPE = 'exact-first-counterexample-inputs-only'


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def digest_tree(root):
    root = Path(root)
    h = hashlib.sha256()
    for p in sorted((x for x in root.rglob('*') if x.is_file()), key=lambda x: str(x.relative_to(root)).encode()):
        rel = str(p.relative_to(root)).encode()
        data = p.read_bytes()
        h.update(len(rel).to_bytes(8, 'big'))
        h.update(rel)
        h.update(len(data).to_bytes(8, 'big'))
        h.update(data)
    return h.hexdigest()


def corpus_payload(values):
    return struct.pack('<I', len(values)) + b''.join(int(v).to_bytes(16, 'little', signed=True) for v in values)


def frame(payload: bytes) -> bytes:
    return struct.pack('<I', len(payload)) + payload


def case_settings(case: str):
    if case == 'clean':
        return {'candidate_root': 'head-clean', 'package_path': 'benchmarks/ts-real', 'report': 'ts-clean-report.json'}
    if case == 'failing':
        return {'candidate_root': 'head-failing', 'package_path': 'benchmarks/ts-real-failing', 'report': 'ts-failing-report.json'}
    raise ValueError(f'unknown case {case!r}')
