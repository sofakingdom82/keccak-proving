# Eight alternatives for 49 channels at width 84

A binary polynomial packing of 49 channels into 84 coefficients would have to realize one of the six small block profiles below or one of two specific five-factor residues. The theorem starts from the original ETHPQ proposition `Packing32.PolyRMFE 49 84`. All eight are necessary alternatives. Their sufficiency and the existence of a width-84 packing remain open. [Original-model theorem](Endpoint49.lean)

| Cubic blocks | Quintic blocks | Septic blocks | Degree-9 blocks | Degree-11 blocks |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 5 | 8 | 1 | 0 |
| 0 | 7 | 8 | 0 | 0 |
| 1 | 4 | 7 | 2 | 0 |
| 1 | 4 | 8 | 0 | 1 |
| 2 | 4 | 8 | 1 | 0 |
| 3 | 3 | 7 | 2 | 0 |

The columns count selected maximal blocks by weight. The profiles omit weight-one blocks and have zero entries for weights above eleven. A block of a given weight can have several factors. The six profiles describe how the readers of the original packing could be distributed. [Checked profile definitions and reduction](ProfileReduction49.lean)

The other alternatives are a 14-channel residue packing on five distinct irreducibles of degrees **2, 4, 7, 7, 7**, or a 15-channel residue packing on five distinct irreducibles of degrees **4, 4, 7, 7, 7**. In this reduction each modulus is clean, which excludes rational, cubic and quintic factors. The local degree-27 implication holds for every clean critical modulus. The degree-29 implication uses the absence of a quadratic divisor, which follows in the relevant ten-quintic profile. [Five-place theorem](FivePlaceShape.lean) · [Assignment argument](ExceptionalRows49.lean)

The finite certificate reduces interval boxes to 72 candidate profiles using 1,652 witnesses. Lean checks both the boxes and every witness. Place counts and interpolation bounds refine those candidates. The generator uses Python to propose the certificate, and the replay checks the four generated Lean source hashes before invoking the Lean kernel. [Certificate checker](CertifyProfiles49.lean) · [Generator](generate-census49.py)

Two reusable local facts enter the reduction. Up to clean odd degree 29, a critical residue cannot have a nonconstant square divisor. The four-factor bound applies to one even irreducible through degree eight and three odd irreducibles of degrees at least seven, including repeated odd factors. The degree-eight case extends playfaculty’s earlier four-factor result through degree six. [Square descent](CleanSquareCut.lean) · [Four-factor polynomial theorem](FourFactorResidue.lean) · [Playfaculty’s earlier proof](https://github.com/playfaculty/keccak-proving/blob/88f4b87a0fbdb7eb1e2cea6b1910ec503e05be0c/research/companions/binary-packing-field-cut/FourResidues.lean)

## Replay and attribution

Use the pinned Lean 4.36.0 and Mathlib environment from the preceding companions. Reproduce the width-46, width-47, width-48 and initial width-49 directories first. Then run the following command with a fresh output path. [Preceding replay and prerequisites](../width49/README.md)

```sh
lake env python3 "$COMPANION/width49-census/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS"
```

sofakingdom82 directed this work with Codex. Codex developed the 49-channel reduction and its certificates. Playfaculty previously published the 48-channel optimum and 64-channel interval, building on the width-46 work. The prior ETHPQ contributors and the companion proofs cited above supply the packing model, shortening, interpolation and local algebra results. The current 64-channel interval remains 111–115. [Prior endpoint and credit](https://github.com/MuncleUscles/keccak-proving/pull/254) · [Reduction of width 111 to four endpoints](../width49/Width111Reduction.lean)
