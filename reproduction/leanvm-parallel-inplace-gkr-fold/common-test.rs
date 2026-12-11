
#[test]
#[ignore = "writes deterministic proof bytes for cross-build comparison"]
fn fold_layout_proofs() {
    use std::time::Instant;
    parallel::set_num_threads(4);
    let dir = std::env::var("LAYOUT_OUTPUT").expect("output directory");
    std::fs::create_dir_all(&dir).unwrap();
    let mut rng = Rng::new(125828);
    let cases = [(0, 1), (513, 2), (257, 3), (1100, 4), (1025, 6), (4100, 8), (8192, 12), (2048, 24)];
    for (n, depth) in cases {
        let shape = Shape::new(n, depth);
        let inputs: Vec<[u64; 25]> = (0..n).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
        let mut committed = vec![F64(0); 1 << shape.stack_log()];
        crate::witness::commit_states(shape, &inputs, &mut committed[..shape.slots() * shape.n()]);
        for word in &mut committed[shape.slots() * shape.n()..] {
            *word = F64(rng.next_u64());
        }
        let start = Instant::now();
        let proof = prove(shape, &inputs, &committed, F128::ZERO);
        let micros = start.elapsed().as_micros();
        verify(shape, &proof).expect("honest serialized proof verifies");
        let bytes = proof.to_bytes();
        std::fs::write(format!("{dir}/{n}-{depth}.bin"), &bytes).unwrap();
        println!("proof n {n} depth {depth} bytes {} elapsed_us {micros}", bytes.len());
    }
}
