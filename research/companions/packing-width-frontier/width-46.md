# Exactly 79 coefficients for 46 binary products

In ETHPQ’s original binary polynomial packing model, **46 independent coordinate products require exactly 79 input coefficients**. An encoder maps each 46-bit vector to a polynomial of degree at most 78. A decoder recovers all 46 coordinate products from the ordinary product of two encoded vectors. The construction in PR 140 attains width 79. The lower bound rules out every binary-linear encoder and decoder at width 78. [Original-model theorem](OriginalWidth46.lean) · [Matching construction](https://github.com/MuncleUscles/keccak-proving/pull/140) · [Model from PR 7](https://github.com/MuncleUscles/keccak-proving/pull/7)

The proof gives **7k ≤ 4d + 9** for a packing of k ≥ 46 channels into d coefficients. At 50 channels the lower bound rises from 85 to 86. At 64 channels the bounds are still 110 and 115. [Previous bound](width-45.md)

There is now a concrete route to a 111-coefficient lower bound for 64 channels. Any 64-channel packing at width 110 would imply a 47-channel packing at width 80 or a 48-channel packing at width 82. Excluding both smaller cases would rule out width 110. Both smaller cases remain open here. [Checked reduction](PackingFrontierApplications.lean)

## Why six finite quintics cannot fit

Assume a width-78 packing. One configuration surviving the earlier bounds has seven blocks of weight five and seven of weight seven. Their total weight is 84. Each block carries local linear checks. The sum of their check dimensions is 35, and all the checks lie in an ambient space of dimension 32. At least three independent relations among them follow. Choose a three-dimensional binary space of these relations.

A relation assigns a linear functional to each block, with their sum zero on every polynomial of degree at most 77. Extend the polynomial inputs by one degree and consider the larger collection of all local functionals allowed by the blocks. On inputs through degree 77 their relation space has dimension six. At degree 78 it has dimension five. Restricting degree 78 to degree 77 embeds the second space into the first. Its image is therefore a hyperplane. The new argument uses this restriction to tell which relations can lift by one degree. [Restriction and dimensions](PackingProjectiveRelations.lean)

Each finite block of weight five has projection of rank at most two on the chosen three-dimensional space. Some nonzero relation therefore vanishes on that block. This relation cannot lift. A lift would still vanish on the finite block, and the remaining blocks have total weight 79. Interpolation on polynomials of degree at most 78 forces every component of that lift to vanish. Two blocks cannot share the same nonzero witness either, since removing both leaves weight 74, within the degree-77 interpolation bound.

At most four vectors of a three-dimensional binary space can lie outside the hyperplane of liftable relations. Each finite quintic requires its own such vector. But at most one of the seven quintics contains the place at infinity, so at least six are finite. This rules out the configuration. [Finite projection bound](PackingProjectiveRelations.lean) · [Application to the seven-quintic profile](PackingWidth46Counts.lean)

The same counting argument works in other dimensions. In a binary relation space of dimension r + 1, the selected coordinate kernels have at most 2ʳ nonzero vectors in total when removing any one selected finite block leaves weight at most n + 2. Here n denotes the input polynomial degree bound, the blocks are pairwise disjoint projective divisors of positive weight at most n, and their total weight exceeds n + 1. The proof sums each kernel’s actual number of nonzero vectors. [General polynomial theorem](PackingFrontierApplications.lean)

## Accounting for all the other block configurations

The integer certificate covers the reader assignments that could carry 46 channels. One further candidate has ten quintics, one septic and a degree-23 block. The ten quintics use the available rational and quintic places and the unique quadratic place. Without that quadratic place, the degree-23 block cannot supply the extra reader the packing would need. The proof includes the case of repeated odd factors in one polynomial. The other terminal profiles fail the small-place counts or weighted relation bounds. Lean checks the certificate's coverage as well as its individual exclusions. [Degree-23 argument](PackingOddDegree23.lean) · [Reader bounds](PackingWidth46Counts.lean) · [Certificate generator](generate-width-46.py)

## Replay and authorship

Use the same pinned Lean 4.36.0, Mathlib and seven public input artifacts as the 45-channel proof. In the pinned Mathlib environment, use a fresh build directory and run the following command. It regenerates the finite certificate and checks the chapters at trust level zero. The endpoint declarations are `OriginalWidth46.exact46` and `OriginalWidth46.rate`. The last chapter checks `ProjectiveLiftBudget.budget` and `Width110Reduction.remaining`. [Input digests and build order](replay.py) · [45-channel replay setup](width-45.md)

```sh
lake env python3 "$COMPANION/replay.py" --original46 "$INPUTS" "$BUILD"
```

sofakingdom82 directed this work and selected the original 37-channel question. Codex developed and checked the proofs in an isolated VM. The proof builds on ETHPQ’s packing model, shortening and field obstructions, the earlier packing-width proofs, and the construction in PR 140. [Prior work and original 37-channel proof](https://github.com/MuncleUscles/keccak-proving/pull/129) · [Uniform lower bound](https://github.com/MuncleUscles/keccak-proving/pull/203)
