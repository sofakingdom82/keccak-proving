# Six exclusions leave two five-field residues

A packing of 49 binary channels at coefficient width 84 would force a residue packing on one of the following products of distinct irreducible factors. The Lean theorem starts with the original ETHPQ proposition `Packing32.PolyRMFE 49 84`. [Checked theorem](PlaneCensus49.lean)

| Residue channels | Factor degrees |
| ---: | :--- |
| 14 | 2, 4, 7, 7, 7 |
| 15 | 4, 4, 7, 7, 7 |

The previous reduction also allowed six small profiles. For each, the block relations give a three-dimensional space of binary homogeneous polynomials of degree five or six. Eleven projective places are available for marking the blocks. Coprimality ensures that different marked blocks need different places. Each cubic block has to divide at least three of the seven nonzero forms in the space, and each quintic block at least one. [Earlier eight alternatives](../width49-census/README.md) · [Relation space](ManyBlockPlane.lean) · [Distinct marks](MarkedPlane49.lean) · [Necessary counts](OccupiedSites49.lean)

Lean chooses a canonical basis for every such space. Three binary integers encode its basis, and exclusive-or gives the other four nonzero forms. Lean checks the place masks against polynomial divisibility, including the place at infinity. The finite tests count the available places for cubic blocks, quintic blocks and their union. Every canonical basis fails at least one necessary count in each of the six profiles. [Canonical basis](BinaryPlaneBasis.lean) · [Mask semantics](LocalMaskWitness.lean) · [Enumeration](PlaneWords49.lean) · [Connection to the six profiles](SmallPlaneProfiles49.lean)

Both five-field questions remain open at this commit. Excluding both would rule out width 84 at 49 channels. The earlier reduction of the 64-channel width-111 question also has branches at 50, 51 and 52 channels. [Width-111 reduction](../width49/Width111Reduction.lean)

## Replay

Build the preceding companions using their pinned Lean 4.36.0 and Mathlib environment. Then run the following command with a fresh output directory. The included modules check all finite cases by kernel reduction. The final axiom report contains `propext`, `Classical.choice` and `Quot.sound`. [Previous build instructions](../width49-census/README.md)

```sh
lake env python3 "$COMPANION/width49-planes/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES"
```

sofakingdom82 directed this work with Codex. Codex developed the six exclusions and their formalization. The proof builds on the earlier local field bounds, block relations, projective place catalogue and the width-49 census. Playfaculty published the preceding 48-channel optimum and 64-channel interval. [Earlier work and contributor attribution](../width49-census/README.md) · [Playfaculty’s PR](https://github.com/MuncleUscles/keccak-proving/pull/254)
