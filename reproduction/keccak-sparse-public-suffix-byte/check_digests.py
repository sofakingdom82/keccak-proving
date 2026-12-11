#!/usr/bin/env python3
"""Compare each native circuit output to PyCryptodome's Ethereum Keccak-256."""
import sys
from pathlib import Path
from Cryptodome.Hash import keccak

data = Path(sys.argv[1]).read_bytes()
record_size = 64 + 32
expected_count = 12 * 256
if len(data) != record_size * expected_count:
    raise ValueError(f'unexpected digest record file length: {len(data)}')
for record in range(expected_count):
    start = record * record_size
    message = data[start:start + 64]
    actual = data[start + 64:start + record_size]
    reference = keccak.new(digest_bits=256, data=message).digest()
    if actual != reference:
        raise ValueError(f'digest mismatch at record {record}')
print(f'{expected_count} Ethereum Keccak-256 digests matched PyCryptodome')
