# Computing an entire suffix-byte family of Ethereum Keccak-256 digests

Fix an arbitrary 63-byte prefix and append each of the 256 possible last bytes. One XOR/AND circuit computes all 256 ordinary Ethereum Keccak-256 digests with at most **8,494,011 binary AND gates**. Constants and XOR gates are free in this model. The bound applies to every shared prefix and counts gates, not elapsed runtime.

| Stage | Total binary ANDs |
| --- | ---: |
| Round 1 | 1,600 |
| Round 2 | 6,408 |
| Round 3 | 244,851 |
| Rounds 4 through 22 | 7,782,400 |
| Final two rounds, digest outputs | 458,752 |
| Total | 8,494,011 |

The first three rounds share work across the public byte. At each nonlinear output bit, the circuit removes the known value of each operand on the all-zero shared message. It samples products only at tag masks that can occur in their Boolean polynomial. XOR interpolation recovers every other value, including when the sample set omits some strict submasks. The full formal artifact proves the resulting gate order, support propagation, exact early-round counts and agreement with EthLib's byte-level function.

## Reproduce the native comparisons

Use Python 3 with the Cryptodome namespace (pycryptodomex), a C++20 compiler and GNU Nettle 3 with libnettle.so.8. From this directory run the following.

```sh
python3 generate_plan.py 63 /tmp/keccak-plan.bin --general
c++ -std=c++20 -O2 -Wall -Wextra -Werror verify.cpp -Wl,-l:libnettle.so.8 -o /tmp/keccak-verify
/tmp/keccak-verify 63 /tmp/keccak-plan.bin digests /tmp/keccak-records
python3 check_digests.py /tmp/keccak-records
/tmp/keccak-verify 63 /tmp/keccak-plan.bin general
```

The general support plan above is the one certified for byte 63. The native checker runs 12 shared messages, including zero, all ones and deterministic pseudorandom data. It compares intermediate states, every final lane with Nettle, and the optimized digest readout with Nettle's first four output lanes. The binary records hold the original 64 bytes followed by the optimized 32-byte digest. The Python checker independently hashes each original input with Ethereum Keccak-256. General mode also tests arbitrary common 1,600-bit initial states with the tag XORed in.

Repeating those commands with byte positions 0 through 63 checked 393,216 complete states across both modes, and 196,608 byte-level digests against PyCryptodome. Byte 63 is the proved suffix position. The binary gate count is computed from selected bit masks. Vectorized software executes additional instructions to test the reconstruction.

The 24-product penultimate cut and its masks come from instasamer. The single-digest comparison and byte-level sponge identities come from acastellana. The Boolean cube and round identities build on using-system and acastellana, respectively. [Digest cut](https://github.com/MuncleUscles/keccak-proving/pull/284) · [Single digest](https://github.com/MuncleUscles/keccak-proving/pull/404) · [64-byte sponge](https://github.com/MuncleUscles/keccak-proving/pull/526) · [Boolean cube](https://github.com/MuncleUscles/keccak-proving/pull/476) · [Round identities](https://github.com/MuncleUscles/keccak-proving/pull/435) · [General affine tag family](https://github.com/MuncleUscles/keccak-proving/pull/533)

SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
