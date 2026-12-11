# Seven shared products for a packed Keccak row

The pinned stable prover computes five ordinary binary polynomials per row. For a public embedding unit `u` and cyclic lanes `a,b,c,d,e`, its first output is `b*c + u*(a+c)`. Addition is XOR. The reference calls the eight-lane carryless multiplier twice per output. The patch keeps both embedding tables, all 47 product coefficients and the proof transcript.

## Schedule

| Product | Expression |
| --- | --- |
| p | ab |
| q | (a+c)(b+u) |
| r | (b+e)u |
| s | cd |
| t | (b+d)u |
| v | (c+e)(d+u) |
| w | (a+u)(e+u) |

The five outputs are `p+q`, `s+t`, `s+v`, `r+t+w+u²` and `p+r`. The pinned public unit's square is a compile-time word. Direct expansion proves all five identities over any commutative ring of characteristic two.

## Lower bound

The six formal inputs are the five lanes and the uniform unit. Each charged wire multiplies two arbitrary binary linear forms. All outputs can share the wires. An arbitrary affine Boolean output correction is free, so square terms disappear when testing necessity on Boolean inputs.

For an output combination, evaluate the alternating second difference at all six coordinate directions. Each product contributes a row with at most four possible values. The 31 nonzero output combinations have polar ranks four (11 combinations) or six (20 combinations). Thus the five outputs are independent, and a six-wire routing would map their binary combinations into a dimension-five subspace of six bits that avoids every singleton. Translating this subspace by any singleton gives its entire complement, so every one of the 15 two-wire words belongs to the subspace. Those words yield distinct nonzero output combinations with at most 16 possible polar rows. Only 11 qualify.

Once the unit is fixed, taking the five second differences at adjacent pairs of state coordinates gives the five independent unit vectors. Four state-dependent wires would allow only 16 binary readout masks for 32 output combinations. At least five state-dependent products are necessary, and the seven-product schedule has exactly five plus two multiplications by the unit.

The pinned unit is `0xb1b9b1`. Writing `x` for the binary polynomial variable, its decomposition is `(1+x⁸+x¹⁶)(1+x⁴+x⁵+x⁷)+x¹¹`. Six shifts and six XORs apply it to a word. The fastest software block in the comparison uses this identity on the direct row. The shared row can also use it on its two unit products.

The bound concerns uniform ordinary polynomial products with XOR wiring. A different fixed packing can make multiplication by its known unit cheaper through shifts. Misaka-eth's sparse-unit construction gives such a specialization. [Sparse-unit packing](https://github.com/MuncleUscles/keccak-proving/pull/446)

## Reproduce

Apply `seven-products.patch` and `proof-fixtures.patch` to leanVM at commit `daa959283d51d0c63bb85b475db02f271df5ba84`. The reference product blob is `5132e63807035732f47bdbba9e7beaf72c71a4ed`. The Rust workspace needs the pinned toolchain and dependencies. [Pinned product pass](https://github.com/leanEthereum/leanVM/blob/daa959283d51d0c63bb85b475db02f271df5ba84/crates/stable_prover/keccak_gkr/src/product.rs)

```sh
python3 verify_row.py
git apply seven-products.patch
git apply proof-fixtures.patch
RUSTFLAGS='-C target-cpu=x86-64' cargo test --locked --offline --release -p stable_keccak_gkr --lib
RUSTFLAGS='-C target-cpu=x86-64' cargo test --locked --offline --release -p stable_keccak_gkr --lib product::shared_row_tests::shared_product_benchmark -- --ignored --exact --nocapture
LAYOUT_OUTPUT=/tmp/shared-proofs RUSTFLAGS='-C target-cpu=x86-64' cargo test --locked --offline --release -p stable_keccak_gkr --lib tests::fold_layout_proofs -- --ignored --exact --nocapture
```

Use `-C target-cpu=native` for the native build. To generate control transcripts, apply only the proof-fixture patch to a clean copy of the same pin. The fixtures verify each proof and record its serialized bytes. `comparisons.json` contains all eight reference hashes and the raw timings.

## Measurements

On an Intel Core i7-10700K, the baseline x86-64 build uses the project's scalar software multiplier. The native build uses hardware PCLMULQDQ. The benchmark rotated all four variants over 24 trials per backend, reversing the order every four trials. The first four trials were warmup. Every sample covered 20,480 eight-lane rows and six complete 512-instance block sums.

| Row schedule | Software row | Software block | Native row | Native block |
| --- | ---: | ---: | ---: | ---: |
| Original ten products | 7.561 µs | 14.610 ms | 73.61 ns | 5.181 ms |
| Seven shared products | 6.585 µs | 12.663 ms | 94.31 ns | 5.201 ms |
| Direct row with fixed-unit shifts | 3.858 µs | 9.952 ms | 63.75 ns | 5.255 ms |
| Shared row with fixed-unit shifts | 4.687 µs | 10.234 ms | 86.88 ns | 5.254 ms |

The patch selects the direct row with fixed-unit shifts for the pinned software x86-64 backend. This reduced the full product block by **31.9%** on this host. A software build with different embedding coefficients falls back to the uniform seven-product scheme. Hardware-enabled builds keep the direct implementation. The native and software builds both passed the test suite. Eight verified fixture proofs matched the original pin byte-for-byte, totaling 1,632,148 bytes per comparison. These timings cover the product kernel and its block summation on one processor.

Zuoji-dev proved the semantics of the pinned two-call product, instasamer verified the pinned packing and JspIIV published an independent row-tiling approach to product-pass scratch space. [Product semantics](https://github.com/MuncleUscles/keccak-proving/pull/215) · [Pinned packing](https://github.com/MuncleUscles/keccak-proving/pull/273) · [Row tiling](https://github.com/MuncleUscles/keccak-proving/pull/545)
