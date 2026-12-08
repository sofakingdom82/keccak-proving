# Exact packing width for 51 binary channels

The least width for 51 coordinatewise binary products in the original single-encoder polynomial model is **89**. The existing construction attains 89. The new lower bound excludes every width through 88. A packing of 64 channels at width 111 would consequently require a packing of 52 channels at width 90. The exact width for 64 is still open. [Original-model theorems](OriginalWidth51.lean) · [Preceding factor classification](../width51-factors/README.md)

The previous reduction left three squarefree quotients. All had three degree-seven field factors. Their remaining factors had degrees (2, 8), (4, 8), or (6, 6). In the first case, the quadratic and octic projections force an impossible distribution of the sixteen readers. [Quadratic–octic argument](OcticSplit51.lean)

For the two seventeen-reader cases, consider the two even fields together. When two reader groups each contain an element invertible in both coordinates, their cross-products must land in a decoder kernel of dimension at most five. A product-space transform forces the two groups, after rescaling by units, into a four-dimensional subalgebra. This algebra has a quadratic scalar, limiting each such group to at most two readers beyond its septic allowance. Groups supported on a single axis require a separate argument. In the two-sextic case, the proof bounds them using the dimensions of both projections and then considers how many groups have an invertible element. All cases fall short of seventeen. [Product transform](ProductTransform51.lean) · [Subalgebra](SubalgebraRoots51.lean) · [Quartic–octic exclusion](RegularGroups51.lean) · [Sextic–sextic exclusion](SexticEnd51.lean)

## Replay and attribution

Build the preceding factor classification with Lean 4.36.0 and its pinned Mathlib environment. The last argument below must be a fresh output directory. The replay checks 13 new modules at trust level zero. The three final statements depend on propext, Classical.choice and Quot.sound. [Prerequisite builds](../width51-factors/README.md)

```sh
lake env python3 "$COMPANION/width51-exact/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the final three exclusions and their application to 64 channels. The product-space argument adapts the linear Kemperman transform to these finite product algebras. Earlier contributions include the binary packing model, the known upper construction, the width-frontier reductions and playfaculty’s field cut. [Eliahou and Lecouvey’s transform](https://arxiv.org/abs/0802.3523) · [Preceding proofs and credit](../width51-factors/README.md) · [Project submission for the field case](https://github.com/MuncleUscles/keccak-proving/pull/365)
