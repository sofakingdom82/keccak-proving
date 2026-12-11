# Optimal multiplier covers for the full Keccak permutation

On the 34-variable affine slice used in ETHPQ PR 519, 85 binary rank tests suffice for the conditional 1,630-AND lower bound. The earlier certificate used 155. The 85 tests attain the minimum for any fixed family of two-dimensional multiplier spaces required to cover every codimension-three obstruction. This comparison concerns the number of matrices. It keeps the same Keccak inputs and the same lower bound.

Group the first eight multiplier coefficients into four pairs. In each pair, multiplication by a root of X²+X+1 maps (a,b) to (b,a+b). Each of the 255 nonzero masks belongs to one orbit of size three, giving 85 field lines. A five-dimensional binary subspace contains two independent orbit members because two linear membership tests in a quotient of dimension three cost at most six of the eight dimensions. The project’s full-round circuit obstruction then gives the claimed rank implication. For the lower bound on the number of test planes, count the nonzero binary functionals killing a plane and iterate the hyperplane bound. The successive minimum counts are 1, 5, 21 and 85.

The finite-geometry construction and counting bound are classical. The contribution applies them to the simultaneous-multiplier obstruction for Keccak, supplies a Lean proof, and tests the resulting coefficient matrices. [Earlier Keccak result](https://github.com/MuncleUscles/keccak-proving/pull/519) · [Etzion and Vardy on covering designs](https://arxiv.org/abs/0912.1503) · [Blackburn and Etzion on normal spreads](https://etzion.net.technion.ac.il/files/2016/02/P88.pdf)

## Reproduction

Use the two coefficient files in this directory, the two spread checkers, and the included low-pivot elimination routine. The latter also appears in the [earlier pinned reproduction](https://github.com/sofakingdom82/keccak-proving/tree/273bddb5d436630376b3bb146eb76a61f2902f54/reproduction/keccak-f1600-multiplier-1630). The earlier directory also contains the Keccak evaluators and instructions for regenerating the coefficients. Both full 24-round permutation implementations produced identical bytes at all five dimensions from 30 through 34.

| Free input bits | Multiplier field | Matrices | Minimum binary rank | Coefficient SHA-256 |
| --- | --- | ---: | ---: | --- |
| 34 | GF(4) | 85 | 1,600 | `1360e8346f967a6b81d01463fad0450bcf193e2d0f578d082bfff247ee640b32` |
| 30 | GF(16) | 4,369 | 1,600 | `a2f2d891798305170f3029f486bcaa20c32f0ec9b179358e9509ba72a6ada5ed` |

```sh
c++ -O3 -std=c++20 spread_rank.cpp -o spread_rank
./spread_rank 34 2 rows34.bin
./spread_rank 30 4 rows30.bin
python3 spread_rank.py rows34.bin 34 2
python3 spread_rank.py rows30.bin 30 4
```

The C++ verifier normalizes the highest nonzero field coordinate and eliminates from high pivots. The Python verifier partitions all nonzero binary vectors into multiplication orbits and eliminates from low pivots. The GF(16) experiment supports the earlier 1,626 criterion on 30 input bits and uses 4,369 field lines in place of 11,811 binary subspaces. The concrete coefficients and Gaussian eliminations are numerical evidence.
