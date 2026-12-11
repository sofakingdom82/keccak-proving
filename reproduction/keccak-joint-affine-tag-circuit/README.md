# A joint 24-round Keccak circuit over public tag values

Consider a shared private message and k public tag bits. Each input-state bit may be any affine GF(2) expression in those bits. One chronological circuit returns all 1,600 output bits of the pinned EthLib Keccak-f[1600] for each of the 2^k tag values. The model charges one gate per binary AND. Arbitrary XOR wiring and constants are free. The theorem permits arbitrary message length and placement of tag and message bits. [EthLib Keccak](https://github.com/ethereum/EthLib)

For round r, numbered 1 through 24, define h = min(k, 2^r − 2). The construction spends 1,600 times the number of k-bit vectors of Hamming weight at most h. Add those counts across the 24 rounds.

| Round | Tag assignments requiring fresh products when k = 8 | Binary AND gates |
|---|---:|---:|
| 1 | 1 | 1,600 |
| 2 | 37 | 59,200 |
| 3 | 247 | 395,200 |
| 4 through 24 | 256 per round | 8,601,600 total |
| All rounds | 5,661 | 9,057,600 |

The 256 independent standard full-state circuits cost 9,830,400 ANDs. Joint evaluation saves 772,800. All tag outputs are available together. These are binary AND counts. Computing the affine corrections may add considerable XOR work and storage.

## Why samples on a Hamming ball suffice

After round r each output is a Boolean polynomial of total degree at most 2^r in the tag and message variables combined. Each tag monomial of order at least 2^r − 1 therefore has at most one remaining message variable. Its coefficient is a fixed affine function of the message and already available through XOR wiring. The Möbius transform on the tag cube recovers the other coefficients from the low-weight tag evaluations. This reconstruction is applied after each round, where the sampled ANDs can use the fully reconstructed states from the previous round.

The sample count is sharp for a method given only the degree bound and free message-affine functions. Any smaller fixed set misses a nonzero Boolean polynomial of tag degree at most h. Multiplying it by the product of two message bits gives an invisible non-affine output at some other tag while preserving the total degree bound. Keccak-specific structure can allow further savings.

## Independent comparison

The C++20 program uses the concrete padded 64-byte Keccak-256 input consisting of 63 shared bytes followed by one public tag byte. It compares all 25 output lanes for every tag against GNU Nettle's independent full permutation. It tests 32 prefixes, including all zero, all one and deterministic random values. All 8,192 states and 204,800 lanes matched.

The program obtains the high-order affine coefficients from their values on the zero message and the 504 coordinate messages. This builds fixed wiring data once. For each subsequent message, the program performs exactly 5,661 nonlinear round evaluations, applies the known XOR corrections and returns all 256 full states. Its memory use and software throughput are separate from the AND count.

On a machine with a C++20 compiler and GNU Nettle 3.x, run the following from this directory.

```sh
g++ -std=c++20 -O2 -Wall -Wextra -Werror verify.cpp -Wl,-l:libnettle.so.8 -o verify
./verify
```

Earlier joint constructions share an identical absorbed prefix or products unaffected by two independently variable suffix bytes. This result uses interpolation across the complete affine tag family, where all tag values are public. [Shared prefix](https://github.com/MuncleUscles/keccak-proving/pull/424) · [Two independently variable suffix bytes](https://github.com/MuncleUscles/keccak-proving/pull/428)
