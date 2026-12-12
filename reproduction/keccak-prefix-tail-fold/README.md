# Keep the padding run compressed through Keccak GKR block rounds

Reproduction for `PrefixTail.result`. Target [stable Keccak GKR at daa95928](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/table.rs). The arithmetic in `Summand::pair` stays unchanged throughout this experiment.

## Where the savings come from

Let B = 2^n be the block capacity per segment, W the number of written 512-instance blocks, and S the number of actual segments. The witness holds H = W + [W < B] blocks per segment. The pin already processes one padding representative during fill, then allocates and folds the expanded field table. [#551](https://github.com/MuncleUscles/keccak-proving/pull/551) retains just the low row while awaiting the half challenge. It still allocates B rows per actual segment and expands repeated rows before the remaining folds.

Keep H low rows instead. Aggregate the initial equality weights with the existing `Layer::task_weights`, sample the half challenge, regenerate each high row once and bind in its original slot. The result is a live prefix followed logically by a run of identical rows P. P can vary between segments. Keep one P at a fixed address throughout all n block rounds.

* With k live rows, score only ceil(k/2) pairs. An odd boundary is a genuine pair of the last live row and P.
* On every later pair both inputs equal P. Their scores are (Z(P), 0, Z(P)). Cache Z(P) once per segment. Multiply by the sum of the remaining equality weights in each round. The optional last coordinate matters when the current claim coordinate vanishes.
* Bind only the active pairs from left to right. Output i consumes rows 2i and 2i+1 before writing i. No earlier output can corrupt those reads. Since binding P to P gives P for every challenge, the suffix stays implicit.
* After n rounds, gather the surviving segment roots into the front of the buffer and use the same primitive with an implicit zero suffix for missing segments. The code keeps the old path for zero or one padding block.

## What Lean checks

The exported result uses the stable 1,600-position cyclic score and field characteristic two. `messages` represents all three weighted coordinates per segment. An arbitrary deterministic `advance` can sum across segments, select the exceptional coordinate, update transcript state and derive the next challenge. The state can include the entire message history. `write` reads and overwrites the same logical buffer. Induction establishes equality with a fully expanded calculation through all block rounds, including each segment's final row. The model begins just after the half fold. The Rust work before this interface and the subsequent segment rounds are tested separately.

At level j there are ceil(W / 2^j) groups containing a written leaf. For any grouping of distinct leaves into disjoint slots of capacity 2^j this is the minimum possible number of occupied groups. The theorem gives the exact threshold for an injection into k groups. For W > 0 the number of active pairs across all n block rounds per segment is

    sum_{j=1..n} ceil(W / 2^j) = n + W - 1 - popcount(W - 1).

For W=0 the count is zero. The prefix count includes boundary pairs. It excludes the cached diagonal, the half and segment rounds, suffix weight addition, and extra endpoint work at exceptional coordinates. This is a group occupancy result. Other circuits or recomputation policies could have different costs.

Example with B=16, W=9, S=24. Instead of 15 block-round pairs per segment the counts are 5+3+2+1=11 plus one diagonal evaluation for the cache. The persistent field-table payload falls from 384 to 240 rows (9,830,400 to 6,144,000 bytes). At the same depth with B=32, W=9, only 12 live pairs remain out of 31. The storage comparison excludes commitments, witness storage, temporary high rows, equality tables and the S cached scalars.

## Reproduce

Use a fresh disposable checkout of leanVM at `daa959283d51d0c63bb85b475db02f271df5ba84`. Set D to the absolute path of this directory. The transcript fixture is a test-only change. The cached patch consolidates the predecessor implementation so that no earlier patches need to be fetched. The production delta against it is `prefix.patch`. Use cached dependencies with Rust 1.100.1 and the workspace's native release flags.

```sh
set -eu
tmp=$(mktemp -d)
testlib() { cargo test --offline --locked --release -p stable_keccak_gkr --lib "$@"; }
fixtures() {
  export LAYOUT_OUTPUT="$tmp/$1"
  testlib fold_layout_proofs -- --ignored --nocapture
  (cd "$LAYOUT_OUTPUT" && sha256sum -c "$D/proofs.sha256")
}
git apply "$D/proof-fixtures.patch"
fixtures pin
git apply "$D/cached.patch"
fixtures cached
git apply "$D/prefix.patch"
git apply "$D/checks.patch"
testlib
fixtures prefix
diff -qr "$tmp/pin" "$tmp/cached"
diff -qr "$tmp/pin" "$tmp/prefix"
testlib measure_prefix -- --ignored --nocapture
python3 "$D/summarize.py"
```

The nine fixtures total 2,051,524 bytes and span all eight supported depths. Each proof is verified before serialization. Additional tests compare the prefix against every written count at widths 2 through 32 (powers of two), both endpoint modes and challenges 0, 1 and random. Separate tests set each claim coordinate to zero in turn and compare the final row, sumcheck state, challenge vector and proof bytes. An empty witness, oversize shapes, and one-block padding are covered.

## Post-skip timings

Intel Core i7-10700K, four threads. Same process and inputs, alternating order, one discarded warm-up and ten timed pairs per shape. Both paths include the half fold, every block round and every segment round. Allocation of the persistent table is outside the timings. The first implementation is the cached #551 baseline. Use `summarize.py` to read the archived `samples.txt`. The last column is the median of paired relative changes. Negative means less time.

| Capacity | Inputs | Depth | Cached µs | Prefix µs | Change |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8192 | 4097 | 1 | 201519 | 155616 | -22.79% |
| 16384 | 4097 | 1 | 205352.5 | 155651 | -24.31% |
| 8192 | 6500 | 1 | 265595 | 219363 | -17.19% |
| 8192 | 4097 | 12 | 18048.5 | 14056.5 | -22.86% |
| 8192 | 4097 | 24 | 10286.5 | 8054 | -22.02% |

Timings include scheduling and locality effects. They do not predict whole-prover performance. The 16384-capacity case is deliberately oversized.

## Attribution

Original work by sofakingdom82 with OpenAI Codex under CC0-1.0 OR MIT OR Apache-2.0. Includes code from leanEthereum's leanVM under the included MIT license. Prior work includes [the held-task skip](https://github.com/MuncleUscles/keccak-proving/pull/205), [fill and padding](https://github.com/MuncleUscles/keccak-proving/pull/207), [the compact segment table](https://github.com/MuncleUscles/keccak-proving/pull/543), and [the cached half round](https://github.com/MuncleUscles/keccak-proving/pull/551). [#702](https://github.com/MuncleUscles/keccak-proving/pull/702) changes the arithmetic within each pair. This experiment uses the original arithmetic.
