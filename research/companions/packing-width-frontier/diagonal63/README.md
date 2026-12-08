# Four lower bounds for binary polynomial packing

In the original shared-encoder model, 56 channels require at least 98 coefficients, 61 require at least 107, 62 require at least 109, and 63 require at least 111. The previously established interval for 64 channels is [112, 115]. [Earlier endpoint](../width112/README.md)

| Channels | Excluded width | Lean theorem |
| ---: | ---: | --- |
| 56 | 97 | [Frontier56.lower56](Frontier56.lean) |
| 61 | 106 | [Frontier61.lower61](Frontier61.lean) |
| 62 | 108 | [Grid62.lower62](Frontier62.lean) |
| 63 | 110 | [Grid63.lower63](Frontier63.lean) |

At 56 channels the rate bound limits every maximal tight support to weight seven. Fifteen weight-seven supports would force at least fourteen finite coordinates to vanish somewhere on a four-dimensional binary space of relations. Only eight different relations are available outside its lifting hyperplane. The remaining profiles violate the weighted count. [Finite septic argument](EdgeSepticBudget.lean) · [Profile cover](Frontier56.lean)

At the next three widths, shortening on a tight support must leave at least 57 channels. This limits the largest support to weight seven at 61 channels, nine at 62 and eleven at 63. Lean checks every remaining profile using shortening, the weighted relation count, pairwise separation of zeros or the lifting hyperplane. The 62- and 63-channel certificates use two independent counts of the small projective places. [Shortening geometry](DiagonalBlocks.lean) · [Witness rules](DiagonalWitness.lean) · [62-channel certificates](Grid62Rows.lean) · [63-channel certificates](Grid63Rows.lean)

## Replay

Build the preceding width-112 proof with Lean 4.36.0 and its pinned Mathlib. The final argument below is a fresh output directory. The replay checks all 32 additional modules at trust level zero. The four endpoint theorems use only propositional extensionality, classical choice and quotient soundness. [Prerequisite builds](../width112/README.md)

```sh
lake env python3 "$COMPANION/diagonal63/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112" "$BUILD_DIAGONAL63"
```

sofakingdom82 directed this work with Codex. Codex derived the new bounds, the relation-space estimates and the profile certificates. They extend the earlier reader-shortening, interpolation and projective-relation arguments. [Reader-shortening proof](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Earlier frontier proofs and provenance](../width112/README.md)
