# Exactly 85 coefficients for 49 binary channels

A single unreduced binary polynomial product can carry 49 independent coordinate products at coefficient width d exactly when d ≥ 85. The main Lean statement uses the original ETHPQ definition `OriginalTrack.Packing32.PolyRMFE`. Width counts input coefficients, so width 85 allows input polynomials of degree at most 84. The upper bound uses the existing construction. [Exact theorem and uniform lower bound](OriginalWidth49.lean)

A hypothetical width-84 packing leads to one of two residue packings. Each is a product of five binary fields. The first row would require 14 channels, and the second would require 15. The local theorem rules out both in a common argument. [Six preceding exclusions](../width49-planes/README.md) · [Five-field bound](FiveFieldCapacity.lean) · [Chinese remainder reduction](FivePlaceResidue.lean)

| Field degrees | Channels required | Upper bound |
| --- | ---: | ---: |
| 2, 4, 7, 7, 7 | 14 | 13 |
| 4, 4, 7, 7, 7 | 15 | 14 |

## How the lower bound works

At the critical dimension, each input coordinate can have a nonzero encoder component in at most one of the three degree-seven fields. This uses the single-field and two-field extraction arguments, the existing local capacity bounds and cancellation in a field. Assign each coordinate to its one possible degree-seven field. A coordinate with no such component can join any group. [Column assignment](FiveSepticColumns.lean) · [Two-field extraction](TwoFieldCut.lean)

Each group can carry up to three channels on its degree-seven field alone. Every additional channel needs rank in the two even fields. The product of encoder images from two different groups must vanish after decoding. For groups supported on individual even-field axes, this limits how many additional channels two groups can carry together. When a group has an encoder vector nonzero in both fields, multiplication by it constrains the ranks of the other groups. The resulting upper bound for the three groups together is one channel short in each row. [Group capacities](GroupSepticPrices.lean) · [Axis-supported groups](SingularImagePrices.lean) · [Groups with a vector nonzero in both fields](RegularImagePrices.lean)

The result also improves the uniform bound to `7*k ≤ 4*d + 6` for every packing with at least 49 channels. A 64-channel packing at width 111 would now force a packing at one of three smaller endpoints. Those are 50 channels at width 86, 51 at 88, or 52 at 90. The theorem leaves the 64-channel interval at 111 through 115. [Remaining branches](OriginalWidth49.lean) · [Earlier reduction](../width49/Width111Reduction.lean) · [Earlier 64-channel interval](https://github.com/MuncleUscles/keccak-proving/pull/254)

## Replay

Use Lean 4.36.0 and the same pinned Mathlib environment as the preceding companions. After building those modules, run the following command with a fresh final output directory. [Prerequisite replay instructions](../width49-planes/README.md)

```sh
lake env python3 "$COMPANION/width49-exact/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT"
```

The final module prints the axiom dependencies of the exact-width theorem, uniform bound and three-branch reduction. Each reports `propext`, `Classical.choice` and `Quot.sound`.

sofakingdom82 directed this work with Codex. Codex developed the new five-field bound and its application to 49 channels. Playfaculty supplied the earlier single-field cut, related four-field arguments and the 48-channel optimum. The regular-column proof extends the earlier extraction argument. The upper bound and core polynomial packing model come from the earlier ETHPQ contributions. [Playfaculty’s submission](https://github.com/MuncleUscles/keccak-proving/pull/254) · [Two-field contribution](https://github.com/MuncleUscles/keccak-proving/pull/351) · [Prior companion and attribution](../width49/README.md)
