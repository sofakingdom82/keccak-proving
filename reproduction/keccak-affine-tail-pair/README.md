# Weighted affine scores for stable Keccak GKR

Companion for the Lean theorem `Tail.result`. Target [leanVM at daa95928](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/table.rs#L31-L66), specifically `Summand::new` and `Summand::pair`. The production change is confined to `schedule.patch`. The two test patches can be omitted by implementers.

## From the pinned scores to a five-variable row

Group positions by Keccak y and bit z. Within each group i runs over the five x coordinates cyclically. Write x=(a,b,c,d,e) for the low row and h for the high row. The pin accumulates

    zero = sum_i (w_i (kappa + x_{i+1}) + kappa w_{i+2}) x_{i+2}
    inf  = sum_i w_i (x+h)_{i+1} (x+h)_{i+2}.

Reindex the two linear sums by j=i+2. Thus zero is Q(x) + p·x and inf is Q(x+h), where

    p_j = kappa (w_j + w_{j-2})
    Q(x) = w0 b c + w1 c d + w2 d e + w3 e a + w4 a b
         = A c + B e + C b
    A = w0 b + w1 d,  B = w2 d + w3 a,  C = w4 a.

The last grouping is known from the experimental skip. For direct evaluation add p2,p4,p1 to A,B,C respectively, and pay separately for p0 a + p3 d. For nonzero w1 and w3 precompute

    t = p0/w3,  s = (p3+t w2)/w1,  r = p1 + s w0,  o = s p2 + t p4.

Then the zero score is

    (A+p2)(c+s) + (B+p4)(e+t) + (C+r)b + o.

Indeed the coefficients at a,d are t w3 and s w1+t w2. The duplicate s w0 b and the duplicate offsets cancel in characteristic two. The Rust implementation sums o once over all 320 groups and applies the total after horizontal reduction. All weights are public claim data. The fallback requires no tests or restrictions on coefficients for correctness.

## Costs and scope

Count one per scalar field multiplication, including those accumulated before reduction. No charge for field addition, movement or reduction. There are 320 groups per pair. The pin uses five inner and five outer products for each score. The new infinity cost is 5+3. Zero uses 5+3 with translations or 5+3+2 directly. Lean counts the two paths by pairing each value with a natural cost. Raw precomputed inputs cost zero. A product charges the costs of both children plus one. The program uses each computed subtree once.

| Path | Products per pair | Setup products per layer | Inversions |
| --- | ---: | ---: | ---: |
| Pin | 6,400 | 1,600 | 0 |
| Direct | 5,760 | 1,600 | 0 |
| Translated | 5,120 | 5,440 | 1 |

Both paths prepare five p values per group. In the translated path, a forward pass over 640 pivots builds exclusive prefix products. In reverse order the running inverse times the prefix gives the current reciprocal, then multiplying by this pivot updates the inverse for the preceding step. This costs 3 products per pivot. Computing t,s,r,o adds 1+2+1+2 products per group. The extra stack array is 640 field elements (10,240 bytes). The two stored vectors keep their lengths. Over M evaluations the translated path saves 320(4M-12) products before pricing the inversion. The patch chooses direct if any pivot vanishes or fewer than six coordinates remain after the skip. This heuristic is hardware dependent.

**Lower bound.** With full support the polar radical is spanned by (w0 w2,w1 w3,w2 w4,w3 w0,w4 w1). Q on this vector is the product of all weights. Consequently Q has no nonzero period. If four field-linear measurements T with arbitrary decoder D and field-linear bypass L computed Q, a vector v in the kernel would satisfy Q(tv)=t L(v)=t² Q(v) for every t. Taking t outside {0,1} forces L(v)=0, so v would be a period. But T cannot inject dimension five into four. Two products of affine forms with linear postprocessing and an affine bypass use at most four such measurements, with constants folded into D. Adding or subtracting any p·x just changes the bypass. Three data-dependent products are therefore sharp for this single-output model over F128 with fixed nonzero weights. This does not bound the total number of multiplications by weights, joint two-output circuits, or binary ANDs.

Lean proves the field identities, hot expression costs and measurement obstruction. Indexing, setup counts, batch inversion, SIMD reductions, compiler behavior and timings are outside the theorem. The differential tests exercise those implementation details. No protocol change or claim about full prover latency.

## Reproduction

Use Rust 1.100.1 on x86-64 with the pinned workspace's native CPU flags. Start in a clean copy of leanVM at `daa959283d51d0c63bb85b475db02f271df5ba84`, with dependencies cached. Set D to the absolute path to this directory. Commands below assume a disposable checkout and run offline.

```sh
set -eu
tmp=$(mktemp -d)
git apply "$D/proof-fixtures.patch"
testlib() { cargo test --offline --locked --release -p stable_keccak_gkr --lib "$@"; }
testlib
export LAYOUT_OUTPUT="$tmp/before"
testlib fold_layout_proofs -- --ignored --nocapture
git apply "$D/schedule.patch"
git apply "$D/comparisons.patch"
testlib
export LAYOUT_OUTPUT="$tmp/after"
testlib fold_layout_proofs -- --ignored --nocapture
diff -qr "$tmp/before" "$tmp/after"
(cd "$tmp/after" && sha256sum -c "$D/proofs.sha256")
testlib scores_benchmark -- --ignored --nocapture
python3 "$D/summarize.py"
```

The reference is the original loop renamed and formatted in the same test binary. 80 weight settings × 3 trials × 4 input configurations give 960 pair evaluations against each path. Includes all 32 zero masks, isolated zero pivots, zero kappa, equal rows and zero rows. The end-to-end fixture verifies eight proofs covering all allowed segment depths and compares the serialized bytes across builds.

## Local measurements

Intel Core i7-10700K, Rust 1.100.1 release, native target. Four benchmark invocations, each with a discarded warm-up per size and 12 interleaved trials with varying order. Each sample includes constructor time plus N dense calls, divided by N, with an odd number of repetitions. No core isolation. `samples.txt` contains all 288 samples of this version. `summarize.py` reads the archived samples. Percentage is the median of within-trial relative changes. Negative means less time.

| N | Pin ns/pair | Direct ns/pair | Shifted ns/pair | Direct change | Shifted change |
| ---:| ---: | ---: | ---: | ---: | ---: |
| 1 | 35297.5 | 33731 | 56612.5 | -3.85% | +59.27% |
| 8 | 25665.5 | 23480.5 | 24739.5 | -8.39% | -3.32% |
| 15 | 25091.5 | 22608.5 | 22556 | -10.01% | -9.79% |
| 31 | 24719 | 22284 | 21347 | -10.13% | -13.96% |
| 64 | 24792.5 | 22177 | 21116 | -9.84% | -14.73% |
| 255 | 26218 | 25533 | 24163.5 | -2.52% | -8.57% |

The tests use the deterministic fixture from [#568](https://github.com/MuncleUscles/keccak-proving/pull/568). See [#166](https://github.com/MuncleUscles/keccak-proving/pull/166) for the tail semantics, [#258](https://github.com/MuncleUscles/keccak-proving/pull/258) for the experimental quadratic, [#685](https://github.com/MuncleUscles/keccak-proving/pull/685) for hoisting and the diagonal case, and [#570](https://github.com/MuncleUscles/keccak-proving/pull/570) for the different Boolean-mask model. The diagonal specialization can be applied separately.

Original work by sofakingdom82 with OpenAI Codex. Earlier DeepSeek assistance on radical lemmas. Original contributions under CC0-1.0 OR MIT OR Apache-2.0. The patches include code from leanEthereum's leanVM under the included MIT license.
