# Verified software carryless multiplication for the stable Keccak prover

The pinned software backend scans 64 bits for each wide product. This x86-64 patch uses nine widening integer multiplications, shifts and XORs. The proof target `HoleProduct.machine_correct` equates its 128-bit bit-vector result, read as a binary polynomial, to the product of the two inputs for every input pair. The correspondence between the Lean transcription and Rust is checked by source inspection and the differential and integration tests below. [Pinned source](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/primitives/src/field/lanes/portable.rs)

## Why the integer products work

Split each word by bit position modulo four. Each of the four shifted words has one binary digit per hexadecimal digit. Remove the top four bits of the left input first. Each resulting left residue has at most fifteen possible ones, even after XOR with another residue. In a widening integer multiplication, each convolution coefficient is therefore at most fifteen. No coefficient carries into its neighbor. Masking the low bit of each nibble recovers its parity.

Write a binary polynomial as an even part plus X times an odd part. Multiply the two even parts, the two odd parts, and the sums of the respective parts. XOR recovers the middle coefficient. Repeat for the even and odd residue pairs at stride two. This takes three times three widening products. The four discarded high bits select four shifted copies of the right word. The Lean argument first proves the radix invariant, then the polynomial identities and finally the exact machine-word operations. It models 128-bit wrapping subtraction in the masks. The tests compare against schoolbook on all 4,096 monomial pairs, 256 saturated nibble-pattern pairs, 128 near-saturation pairs and 32,768 seeded random pairs.

## Reproduce

Use two clean copies of leanVM at commit `daa959283d51d0c63bb85b475db02f271df5ba84`. The original portable source blob is `2d54e94390111041318a8363b4bb26942c278474`. Apply `proof-fixtures.patch` to both. Apply `software-product.patch` to the candidate only. Use the pinned Rust toolchain and vendored locked dependencies.

```sh
export RUSTFLAGS='-C target-cpu=x86-64'
cargo test --locked --offline --release -p stable_primitives --lib
cargo test --locked --offline --release -p stable_keccak_gkr --lib
cargo test --locked --offline --release -p stable_primitives --lib software_product_benchmark -- --ignored --nocapture
LAYOUT_OUTPUT=/tmp/keccak-output cargo test --locked --offline --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --exact --ignored --nocapture
```

Use a different output directory for each binary. The fixture driver measures proof generation, then verifies the proof and writes its serialized bytes. Compare each named fixture to `comparisons.json`. Run six pairs of fixture suites, reversing control and candidate order on every pair. The median of the six within-pair ratios was **4.55×**. The absolute medians were **34.36 s** for schoolbook and **7.50 s** for the candidate. All 96 emitted proofs verified, and the eight distinct reference streams totaled 1,632,148 bytes per suite. The timings cover those eight inputs on an Intel Core i7-10700K with hardware carryless instructions disabled. Both the baseline CPU target and the native CPU target passed the primitive and prover unit suites. Native hardware multiplication follows the existing dispatcher. Other architectures retain the pinned scalar implementation.

The four-way kernel benchmark reports 24 trial rounds. The first four warm the code. Each sample covers 32,768 products. Variants 0–3 are schoolbook, direct sixteen products, nine products with four top bits restored, and nine products with saturation repair, respectively. The raw nanoseconds and per-fixture proof timings are in `comparisons.json`.

Thomas Pornin documented packed software multiplication using holes, including the capacity issue for saturated words. Karatsuba supplies the three-product identity. This contribution combines and formally verifies a particular full-width schedule, implements it in the stable prover and measures the effect. [BearSSL](https://bearssl.org/constanttime.html#ghash-for-gcm) · [Modern Computer Arithmetic](https://members.loria.fr/PZimmermann/mca/mca-cup-0.5.5.pdf) · [Earlier formal semantics of the pinned calls](https://github.com/MuncleUscles/keccak-proving/pull/215)
