#!/usr/bin/env python3
import struct

HEADER = bytes.fromhex('0100000008000000000005312e302e30')
MAGIC = b'R0BF'
FORMAT_VERSION = 1


def encode_program_binary(user, kernel):
    if not user or not kernel:
        raise ValueError('user and kernel ELF bytes must both be non-empty')
    return (
        MAGIC
        + struct.pack('<I', FORMAT_VERSION)
        + struct.pack('<I', len(HEADER))
        + HEADER
        + struct.pack('<I', len(user))
        + user
        + kernel
    )


def decode_program_binary(blob):
    def fail(message):
        raise ValueError(f'malformed R0BF program binary: {message}')

    if len(blob) < 16 or blob[:4] != MAGIC:
        fail('bad magic')
    pos = 4
    version, = struct.unpack_from('<I', blob, pos)
    pos += 4
    if version != FORMAT_VERSION:
        fail(f'format version mismatch: expected {FORMAT_VERSION}, got {version}')
    header_len, = struct.unpack_from('<I', blob, pos)
    pos += 4
    if len(blob) < pos + header_len + 4:
        fail('truncated header')
    header = blob[pos:pos + header_len]
    pos += header_len
    if header != HEADER:
        fail('unexpected ABI header')
    user_len, = struct.unpack_from('<I', blob, pos)
    pos += 4
    if user_len == 0 or len(blob) <= pos + user_len:
        fail('missing user or kernel ELF bytes')
    user = blob[pos:pos + user_len]
    kernel = blob[pos + user_len:]
    if not kernel:
        fail('missing kernel ELF bytes')
    return header, user, kernel
