# A 112-coefficient lower bound for 64 binary channels

In the original Keccak packing model, every single-encoder polynomial packing of 64 coordinatewise binary products requires at least **112 coefficients**. The published construction uses 115, leaving the integer interval **[112, 115]**. The same argument shows that 60 channels require at least 105 coefficients. Both bounds hold for all binary linear encoders and decoders. [Original-model statements](Width112.lean)

The earlier proof showed that 64 channels at width 111 would require 52 at width 90. This proof excludes width 111 directly. Whether 52 channels can fit at width 90 remains a separate question. [Previous reduction](../width51-exact/README.md)

## The argument

1. At either proposed width, the packing attains equality in the previously proved inequality (7k \leq 4d+4). Cutting a reader support of weight (w) that costs (e) input dimensions yields a smaller packing. If that packing retains 51 or more channels, the same inequality implies (4w\leq7e). With fewer than 51 channels, the earlier diagonal bound implies (w+2\leq2e). A tight support has (2e=w+1), so its weight is at most seven. Distinct maximal tight supports are disjoint. [Cut and disjointness](EdgeBlocks.lean)
2. Assign each binary output to a maximal support. Supports of weights three, five and seven have baseline capacities of one, two and three outputs. Each of the eleven rational, cubic and quintic projective places can increase the total allowance by at most one, including support of weight one. If the respective block counts are (a,b,c), then (k\leq a+2b+3c+11), (a\leq5), (b\leq10) and (a+b\leq11). [Counting places](EdgeSlots.lean) · [Reader budget](EdgeCharges.lean)
3. A nonzero binary relation between local checks must involve total support weight at least (d+1), by polynomial interpolation. Counting the zero coordinates of all nonzero relations, weighted by block degree, gives a contradiction for every admissible triple. Lean verifies a cover by 14 forbidden subprofiles at 64 channels and 18 at 60 channels. [Weighted relation inequality](EdgeZeros.lean) · [Finite certificates](EdgeCover.lean)

## Replay and attribution

Build the preceding exact 51-channel result first. Run this command with Lean 4.36.0 and the same pinned Mathlib. The last path must be a fresh output directory. All seven new modules compile at trust level zero. [Prerequisite builds](../width51-exact/README.md)

```sh
lake env python3 "$COMPANION/width112/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49" "$BUILD49_CENSUS" "$BUILD49_PLANES" "$BUILD49_EXACT" "$BUILD50_PLANES" "$BUILD50_EXACT" "$BUILD51_PLANES" "$BUILD51_FACTORS" "$BUILD51_EXACT" "$BUILD112"
```

sofakingdom82 directed this work with Codex. Codex derived and formalized the equality argument and the two finite certificates. The proof reuses the original Keccak packing model, reader-shortening, disjoint-divisor interpolation, the earlier weighted zero-count argument and the exact 51-channel result. The existing 115-coefficient construction supplies the upper bound. [Reader-shortening](https://github.com/MuncleUscles/keccak-proving/pull/23) · [Earlier frontier proofs and provenance](../width51-exact/README.md)
