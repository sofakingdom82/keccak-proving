# Reproduce the full-round Keccak simultaneous-multiplier experiment

This experiment supports a conditional Lean theorem for a lower bound of 1,630 binary AND gates in an unrestricted circuit for all 24 rounds and all 1,600 output bits of Keccak-f[1600]. The repository proof is the implication from 155 full-rank tests to the gate bound. The coefficient file and programs here supply independently reproducible numerical evidence for those tests.

Vary the low 34 bits of lane 0, fix lane 1 to 2, and set all other lanes to zero. Each coefficient is the XOR of outputs over the subsets of its mask. The AVX2 calculation covers all 17,179,869,184 inputs and retains the 6,580 masks of weight at least 31. The file lists masks in ascending order. Each has an eight-byte little-endian mask and 25 eight-byte little-endian output lanes. Its SHA-256 is `1360e8346f967a6b81d01463fad0450bcf193e2d0f578d082bfff247ee640b32`.

## Check the supplied coefficients

Run the following commands from this directory on a little-endian Linux x86-64 machine with Python 3 and an AVX2-capable C++20 compiler.

```sh
sha256sum rows34.bin
g++ -std=c++20 -O3 -mavx2 ranks.cpp -o ranks
./ranks 34 5 2 rows34.bin
python3 rank_reference.py rows34.bin 34 5 2
```

The 596 common rows have rank 596. Both programs find rank 1,600 for every one of the 155 two-dimensional subspaces on the first five axes. The C++ program grows echelon bases. The Python program identifies subspaces by their full sets of members and eliminates pivots in the opposite direction.

## Regenerate the coefficients

The vector implementation evaluates four independent Keccak states with AVX2. The alternative build uses the system GNU Nettle permutation. The two commands below also use different tile sizes. Each saves the coefficients on the full cube and its smaller initial faces. Set `OMP_NUM_THREADS` to select the number of workers, up to four.

```sh
g++ -std=c++20 -O3 -mavx2 -fopenmp sparse.cpp -o vector
g++ -std=c++20 -O3 -mavx2 -fopenmp -DSYSTEM_NETTLE sparse.cpp -l:libnettle.so.8 -o system
OMP_NUM_THREADS=4 ./vector 34 12 vector
OMP_NUM_THREADS=4 ./system 34 11 nettle
cmp rows34.bin vector34.bin
cmp rows34.bin nettle34.bin
```

At each split, a coefficient whose mask contains the new axis is the XOR of its left and right child coefficients. A coefficient whose mask omits the axis equals the left child coefficient. The program retains only omissions of at most three axes. The 32-bit and smaller output formats use a four-byte mask.

## Cross-check on 30 variables

The dense tiled implementation supplies a second subset-transform algorithm. Its 4,526 coefficients match GNU Nettle's sparse evaluation on all 1,073,741,824 inputs. The 30-variable coefficient file has SHA-256 `a2f2d891798305170f3029f486bcaa20c32f0ec9b179358e9509ba72a6ada5ed`. Both rank programs find full rank for all 11,811 four-dimensional subspaces on seven axes. The generic multiplier theorem then gives a numerical 1,626 bound.

```sh
g++ -std=c++20 -O3 -mavx2 -fopenmp stream.cpp -o dense
OMP_NUM_THREADS=4 ./dense 30 17 dense
OMP_NUM_THREADS=4 ./system 30 12 nettle
cmp dense30.bin nettle30.bin
./ranks 30 7 4 dense30.bin
python3 rank_reference.py nettle30.bin 30 7 4
```

## Attribution

sofakingdom82 directed the work with OpenAI Codex. The experiment extends the full-round affine-slice work of MuncleUscles, using-system, longbds0108 and yp2025-only, and the earlier single-multiplier reduction by sofakingdom82. GNU Nettle supplies the independent system permutation. The new code and coefficient data use CC0-1.0 OR MIT OR Apache-2.0. [Degree and rank argument](https://github.com/MuncleUscles/keccak-proving/pull/44) · [Formal 1,613 bound](https://github.com/MuncleUscles/keccak-proving/pull/476) · [Numerical 1,621 bound](https://github.com/MuncleUscles/keccak-proving/pull/257) · [Numerical 1,622 bound](https://github.com/MuncleUscles/keccak-proving/pull/282) · [Single-multiplier criterion](https://github.com/MuncleUscles/keccak-proving/pull/511)
