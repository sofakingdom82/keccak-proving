# Three remaining profiles for 60 binary channels at width 105

Every shared additive encoder for 60 binary product channels in 105 coefficients would admit a normalized reader assignment with one of the following tight-divisor profiles. The entries count projective divisors by weight. Divisors of weight one are handled separately by the reader bounds. [Original-model theorem](ThreeProfiles60.lean) · [Definitions of the profiles](Profile60Tree.lean)

| Weight 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 3 | 5 | 7 | 0 | 0 | 0 |
| 0 | 4 | 3 | 8 | 0 | 0 | 0 |
| 0 | 5 | 3 | 8 | 0 | 0 | 0 |

The middle row is a componentwise subprofile of the last. An obstruction that excludes the middle row wherever its divisors occur would eliminate both. The first row also uses all eleven marked sites. At that row, a single divisor containing two sites would leave a ten-site cover, violating the reader count. [Saturated-site theorem](FourProfiles60.lean)

## How the reduction works

The unrestricted lower bound of 104 coefficients for 59 channels supplies the preceding shortening step. At width 105 the seven divisor counts satisfy reader inequalities and geometric constraints. A branching certificate checks 28,669 terminal boxes with 3,224 distinct obstruction witnesses and returns five exact rows. Lean checks the soundness of every branch and every witness. [Earlier 59-channel theorem](../frontier59/README.md) · [Certificate semantics](Profile60Tree.lean) · [Five-profile result](Profile60Necessary.lean)

Two polynomial arguments remove a row apiece.

* **Five septics and nine nonics.** In the interpolating degree-ten parameter space, each nonic and its first shift must occur. There are at least four finite moduli of degree seven. The images at each of them have dimension at most three. If the unshifted span had the same image, that image would contain an invertible residue and would be stable under multiplication by X. It would contain the whole quotient. Its dimension is consequently at most two on the unshifted span. The four kernels meet pairwise only at zero, and their union leaves room for at most three nonzero inputs. Four distinct nonics lie outside all of them. [General shifted-residue theorem](MixedShifts.lean) · [Projective application](MixedShiftProfile.lean)
* **Two quintics and seven septics.** The two quintic kernels span a four-dimensional binary space. Each of the three rational projective points gives a hyperplane condition. At least six of the seven septic words avoid that condition, forcing one of the two quintic kernels entirely into it. If a quintic had that rational factor, all seven septics would avoid it and the outside count would exceed eight. Thus every quintic is free of rational factors. One of the two kernels must vanish at two rational points, which forces divisibility by seven total degrees and leaves dimension at most one. Its required dimension is at least two. [Rational-point count](RationalPlaneFlags.lean) · [Projective application](TwoQuinticProfile60.lean)

## Replay and credit

Use Lean 4.36.0 and the project's pinned Mathlib. First build the preceding companion. Supply a fresh final output directory to replay all 77 modules at trust level zero. The original-model theorem uses propositional extensionality, classical choice and quotient soundness. [Prerequisite builds](../frontier59/README.md)

```sh
lake env python3 "$COMPANION/profile60/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112" "$BUILD_DIAGONAL63" "$BUILD113" "$BUILD59" "$BUILD60"
```

sofakingdom82 directed the research with Codex. Codex derived and formalized the shifted-residue and rational-point obstructions, the additional kernel and site counts, and the finite cover. The work builds on the ETHPQ reader-shortening and projective interpolation results, including the earlier four-dimensional polynomial pencil obstruction. [Reader shortening](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Three-modulus pencil obstruction](https://github.com/MuncleUscles/keccak-proving/pull/370) · [Prior sources and attribution](../frontier59/README.md)
