# Two remaining residues at 50 channels and width 86

If a single ordinary binary polynomial product of coefficient width 86 recovers 50 independent coordinate products using a shared linear encoder and a linear decoder, one of the following local packings exists. Both divisors are clean in the sense of the preceding width proofs. [Lean statement in the original model](PlaneCensus50.lean)

| Divisor degree | Quadratic factor | Required local channels |
| ---: | --- | ---: |
| 29 | Present | 15 |
| 31 | Absent | 16 |

A block profile records how many local blocks have each possible odd weight. The verified census and its arithmetic cuts reduce the search to 17 profiles, of which 14 use small blocks. The clean degree-29 case without a quadratic is excluded by the preceding five-field result. The remaining large blocks give the two rows above. [Profile cuts](ProfileReduction50.lean) · [Residual alternatives](Endpoint50.lean) · [Earlier five-field proof](../width49-exact/README.md)

For the small profiles, a three-dimensional binary parameter space gives seven nonzero words. Each cubic place requires three divisibility incidences and each quintic requires one. The proof identifies the places of the original blocks, so distinct places can be counted separately. For degree-five and degree-six words, Lean checks the finite plane enumeration in shards. For degree-seven words, the degree budget gives three times the cubic count plus twice the quintic count at most 14. The remaining degree-seven configuration would require 17. [Place counts](PlaneOccupancy50.lean) · [Degree-seven inequality](SeventhDegreeIncidence.lean) · [Finite checks and assembly](PlaneCensus50.lean)

One degree-five profile needs a further argument. It would put four readers on a block split into quadratic and quintic fields. The four-channel encoder must have a nonzero message that vanishes in the quintic. Each possible parameter plane spans the quadratic quotient, forcing the block's relation to vanish on its quadratic component. Primitivity of the interpolation relation excludes this. [Projection bound](ReaderProjectionBound.lean) · [Parameter planes](QuadraticPlane50.lean) · [Primitivity](PrimitiveRelation.lean) · [Final small-profile exclusion](SmallEndpoint50.lean)

Either local residue might still exist. This leaves the 50-channel minimum open and the 64-channel coefficient-width interval at 111 through 115. [Previous width-111 reduction](../width49-exact/OriginalWidth49.lean)

## Replay

Use Lean 4.36.0 in the pinned Mathlib environment and build the prerequisite companions in order. Give the final argument a fresh directory name. The replay compiles every source at trust level zero. [Prerequisite replay instructions](../width49-exact/README.md)

```sh
lake env python3 "$COMPANION/width50-planes/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES"
```

sofakingdom82 directed the work with Codex. Codex developed the width-86 census, projection argument and plane exclusions. Earlier ETHPQ contributors supplied the original problem, reader-shortening framework, local packing bounds and earlier census methods. The preceding companions document their individual contributions. [Prior work and attribution](../width49-exact/README.md) · [Reader shortening](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Playfaculty’s single-field cut](https://github.com/MuncleUscles/keccak-proving/pull/254)
