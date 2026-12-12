# Keccak prover and verifier integration

[PR 702](https://github.com/MuncleUscles/keccak-proving/pull/702), [PR 707](https://github.com/MuncleUscles/keccak-proving/pull/707) and [PR 709](https://github.com/MuncleUscles/keccak-proving/pull/709) address per-pair arithmetic, the number of stored and processed rows, and verifier rotation correlations respectively. These additional implementation tests use [leanVM daa95928](https://github.com/leanEthereum/leanVM/tree/daa959283d51d0c63bb85b475db02f271df5ba84).

**For general use, start with `keccak-retain-both.patch`.** It uses the arithmetic from 702 and 709, keeps both half rows per held block to avoid rereading the witness and applies 707's constant-run algorithm to padded block dimensions. If at most one block is padding it uses the dense in-place path from [543](https://github.com/MuncleUscles/keccak-proving/pull/543). One test-only fixture verified all nine transcripts from the [707 packet](https://github.com/sofakingdom82/keccak-proving/tree/d82e6104b8f8a644df159eef966437233876f42a/reproduction/keccak-prefix-tail-fold) byte for byte, spanning all eight supported depths.

**When table memory is the constraint, `keccak-combined.patch`** implements 707's original low-row cache and regeneration with the other two arithmetic changes. It uses half the persistent field-table payload of the retained-both variant. On full batches regeneration takes time.

**For a smaller diff, `keccak-arithmetic.patch`** keeps the original data layout and uses the arithmetic from 702 and 709 only.

## Local measurements

Median percentage changes relative to a separate interleaved run of the pin for each variant. Negative means less time. Each cell is **proving / verifying** for the whole deterministic batch fixture. The comparison includes witness generation and the commitment and opening work inside the pinned test helper. Inputs and the committed input array are prepared before the timer.

| Inputs | Depth | Retain both | Regenerate high | Arithmetic only |
| ---: | ---: | ---: | ---: | ---: |
| 4,097 | 1 | −4.40% / −0.38% | +1.82% / −0.40% | +0.30% / −1.39% |
| 4,097 | 12 | −7.45% / −27.25% | +0.96% / −26.82% | +0.36% / −27.35% |
| 8,192 | 12 | −1.74% / −27.28% | +11.00% / −25.26% | −1.71% / −26.86% |
| 8,192 | 24 | −1.13% / −43.42% | +9.08% / −43.34% | +1.58% / −43.21% |

At depth 12 with 4,097 inputs the unmodified prover allocates 96 persistent rows. Retaining both needs 40. Regeneration needs 20. This is field-table payload only. On the retained-both runs the median proving times were 575.629 ms and 533.715 ms, with verifier medians 6.075 ms and 4.391 ms. At depth 1 there are no intermediate verifier transitions to optimize. Treat small percentage changes as noise. These timings are local engineering measurements. The three Lean claims cover their mathematical components separately.

## Reproduction

Use clean disposable checkouts of the pin with dependencies cached. Apply `combined-fixtures.patch` to each checkout. In the candidate checkout only, additionally apply exactly one of the three production patches. Rust 1.100.1, native release flags, i7-10700K, four worker threads, reduced OS scheduling priority.

```sh
git apply "$D/combined-fixtures.patch"
# Candidate checkout only, for example
git apply "$D/keccak-retain-both.patch"
cargo test --offline --locked --release -p stable_keccak_gkr --lib
export LAYOUT_OUTPUT="$(mktemp -d)"
cargo test --offline --locked --release -p stable_keccak_gkr --lib fold_layout_proofs -- --ignored --nocapture
```

D is the absolute directory containing the patches. Compare the two output directories with `diff -qr`. Each `stack_stat` line gives input count, depth, proving microseconds and mean verification nanoseconds over nine repetitions following a correctness check. Every trial also compares serialized proofs. The two test binaries were built before timing. Alternate pin-first and candidate-first order. Discard trial zero, then use ten pairs for retain-both and arithmetic, eight for regeneration. Run `python3 summarize.py` to summarize the three archived data files. Percentages use the median of within-trial ratios.

Original work by sofakingdom82 with OpenAI Codex under CC0-1.0 OR MIT OR Apache-2.0. Includes leanEthereum/leanVM code under the included MIT license. See the linked submissions for provenance, including #676 for the weight-fusion step and #706 for the earlier carry comparison.
