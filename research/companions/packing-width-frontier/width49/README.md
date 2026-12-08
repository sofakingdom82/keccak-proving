# Four subproblems at width 111 and a four-field bound in degree eight

A 64-channel binary polynomial packing at width 111 would give at least one of the following four packings in the original ETHPQ model. Excluding all four would raise the 64-channel lower bound to 112. The known construction has width 115. [Checked reduction](Width111Reduction.lean) · [Earlier 111–115 interval](https://github.com/playfaculty/keccak-proving/blob/88f4b87a0fbdb7eb1e2cea6b1910ec503e05be0c/research/companions/binary-packing-field-cut/OriginalPacking48.lean)

| Channels | Coefficient width |
| ---: | ---: |
| 49 | 84 |
| 50 | 86 |
| 51 | 88 |
| 52 | 90 |

The induction behind the reduction works for any starting channel count of at least 40 satisfying its stated bounds. A shortening step in a sufficiently large packing must stay above that starting count. Otherwise, the known width floor for smaller packings would contradict the parent width. Applying this induction at the checked 48-channel endpoint proves the uniform inequality `7k ≤ 4d + 7` for all `k ≥ 48`. [General induction and uniform rate](FrontierStep.lean)

## Eight-dimensional field plus three odd fields

Let one field have degree eight over GF(2) and the other three have degrees `2b₁ + 1`, `2b₂ + 1` and `2b₃ + 1`, each at least seven. Their direct product can carry at most `b₁ + b₂ + b₃ + 5` independent binary products under arbitrary shared linear encoding and linear recovery. In particular, one octic field and three septic fields can carry at most 14. This excludes 15 channels in that squarefree degree-29 factorization. Other degree-29 factorizations require their own analysis. [Four-field theorem](OcticFourFields.lean)

Playfaculty's four-field theorem covers even field degrees up to six, using a field-cut lemma and group dimensions. This extension handles degree eight. After assigning each coordinate to at most one odd field, a nonzero octic column in each of two distinct groups would separate the input coordinates into two parts. Products between the parts must fall in an octic decoder kernel of dimension at most three. The earlier octic separation lemma rules this out when the octic encoder has rank at least five. Only one odd group can then use the octic field. The mixed pair bound limits the remaining surplus. The single- and two-field reductions in the code follow playfaculty's presentation. [Earlier four-field result](https://github.com/playfaculty/keccak-proving/blob/88f4b87a0fbdb7eb1e2cea6b1910ec503e05be0c/research/companions/binary-packing-field-cut/FourLanes.lean) · [Octic group argument](OcticGroupAnchor.lean) · [Earlier octic separation lemma](../PackingFourFactors.lean)

## Replay and attribution

After the width-46, width-47 and width-48 replays, run the following command in the same pinned Lean 4.36.0 and Mathlib environment. Use a fresh output directory. [Width-48 replay and prerequisites](../width48/README.md)

```sh
lake env python3 "$COMPANION/width49/replay.py" "$BUILD46" "$BUILD47" "$BUILD48" "$BUILD49"
```

sofakingdom82 directed the research with Codex. Codex developed and checked the induction, packing reduction and octic extension. Playfaculty published the earlier 48-channel optimum, the 64-channel interval and the four-field bound through degree six. The width-46 companion and ETHPQ contributions provide the original field and shortening infrastructure. [PR 254 and prior attribution](https://github.com/MuncleUscles/keccak-proving/pull/254) · [Width-46 companion](../width-46.md)
