# Live Keccak position tables and their exact multiplication cost

This reproduction uses leanEthereum/leanVM commit `daa959283d51d0c63bb85b475db02f271df5ba84`, the ETHPQ track pin. Step 4 binds six bit positions within each of 25 lanes, then five bits of the lane index. For the first six rounds the patch walks the 25 live lanes, consumes the original 1,600-element state, and borrows the incoming weights until their first fold. It folds both live tables in place and materializes 32-entry neighbor views only at the lane boundary. The cubic visits and the final three openings agree with the original prover. [Upstream layer](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/layer.rs)

JspIIV published the shared-neighbor schedule in PR 554. It evaluates the cubics and folds the state and weights across all 32 lanes. The present patch skips the seven zero lanes and reuses the surviving buffers. Across the complete step this takes cubic pair visits from 2,047 to 1,606 and scalar fold interpolations from 4,156 to 3,274. The dense pinned implementation uses 8,188 interpolations. The live implementation needs the 1,600-element incoming state and one 800-element weight buffer. The original borrowed weights, small stack values, transcript, witness and allocator overhead are outside those sizes. [Shared-neighbor implementation](https://github.com/MuncleUscles/keccak-proving/pull/554)

## Formal results

The submitted Lean bundle proves that jointly materializing every node of `a` independent binary interpolation trees of depth `d` takes exactly `a * (2^d - 1)` mixed scalars. A mixed scalar may be an arbitrary function of both the entire input and all challenges. Functions of just one of those blocks and fixed scalar-linear combinations are free. Standard arithmetic circuits with field multiplication fall inside this relaxed lower-bound model. The matching construction supplies one ordinary product per node. For weights and state over all 25 live lanes, the six rounds need exactly 3,150 products. The guarantee assumes independent input rows and requires all intermediate cells. Algorithms that only return the last value or exploit a more restricted input family have different output requirements.

At a Boolean challenge every subtree selects one original leaf. Two challenges and a single marked input leaf isolate an arbitrary internal node. Their mixed difference cancels any table-only or challenge-only preprocessing. All requested nodes have independent mixed-difference vectors, while each mixed scalar adds at most one dimension.

`PositionTranscript.lean` separately proves agreement with the original eleven-round adaptive execution for all inputs over a characteristic-two field. It includes JspIIV’s accepted `Kq.position_rounds` dependency from PR 175 and applies it to the compressed cubic. Run the standalone file with the track’s Lean 4.36 and Mathlib. [Accepted position-round semantics](https://github.com/MuncleUscles/keccak-proving/pull/175)

## Rust replay

Use a clean checkout of the pinned leanVM commit. Substitute the path to this directory for `$REPRO`. For the byte corpus, first apply the fixture patch and save baseline proofs, then apply the optimization and compare all eight files.

```sh
git apply "$REPRO/proof-fixtures.patch"
export RUSTFLAGS='-C target-cpu=native'
export LAYOUT_OUTPUT=/tmp/position-base
cargo test --locked --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --ignored --exact
git apply "$REPRO/live-lanes.patch"
cargo test --locked --release -p stable_keccak_gkr --lib
export LAYOUT_OUTPUT=/tmp/position-new
cargo test --locked --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --ignored --exact
diff -qr /tmp/position-base /tmp/position-new
cargo test --locked --release -p stable_keccak_gkr --lib layer::position_tests::position_benchmark -- --ignored --exact --nocapture
```

The 8 verified proof files totaled 1,632,148 bytes. The dense-control test compares all 44 cubic coefficients and all three openings for each of twelve zero, one and adaptive challenge scenarios. Timings cover the eleven-round position step on one Linux x86-64 host. The pinned dense median was 208.04 µs and the live median was 101.25 µs.

## Direct comparison with PR 554

Download JspIIV’s pinned `keccak-position-shift.patch` first. The control helper verifies its SHA-256 and the resulting source Git blob. The benchmark alternates which implementation runs first, times 64 executions per seed, and excludes the initial seed. It checks matching returned values and the next transcript sample. On the same host the fourteen paired seeds gave medians of 143.57 µs for PR 554 and 100.69 µs for the live tables. Full samples and proof hashes are in `comparisons.json`. [Immutable public control patch](https://github.com/JspIIV/keccak-proving/blob/88cbaaa09881737da90169be66dd939826436659/research/reproduction/keccak-position-shift.patch)

```sh
src=crates/stable_prover/keccak_gkr/src
git show "daa959283d51d0c63bb85b475db02f271df5ba84:$src/layer.rs" > /tmp/position-layer-pinned.rs
python3 "$REPRO/prepare-control.py" /tmp/keccak-position-shift.patch /tmp/position-layer-pinned.rs "$src/position_554_control.rs"
git apply "$REPRO/benchmark-554.patch"
cargo test --locked --release -p stable_keccak_gkr --lib layer::position_tests::compare_554 -- --ignored --exact --nocapture
```
