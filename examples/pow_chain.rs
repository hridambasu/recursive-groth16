//! Mines a short proof-of-work chain and proves it recursively.
//!
//! ```text
//! cargo run --release --example pow_chain -- [--blocks N] [--difficulty D] [--keys FILE]
//! ```
//!
//! With `--keys FILE`, keys are read from FILE if it exists and written to it
//! otherwise, which saves the key generation on later runs.

use rand::{rngs::OsRng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use recursive_groth16::{proof_size, Chain, PowChain, Prover, StateMachine, TickFr};
use std::{
    error::Error,
    fs::File,
    io::{BufReader, BufWriter},
    time::Instant,
};

struct Args {
    blocks: u64,
    difficulty: u32,
    keys: Option<String>,
}

fn parse_args() -> Result<Args, Box<dyn Error>> {
    let mut args = Args {
        blocks: 3,
        difficulty: 12,
        keys: None,
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--blocks" => args.blocks = value()?.parse()?,
            "--difficulty" => args.difficulty = value()?.parse()?,
            "--keys" => args.keys = Some(value()?),
            "-h" | "--help" => {
                println!("usage: pow_chain [--blocks N] [--difficulty D] [--keys FILE]");
                std::process::exit(0);
            }
            other => return Err(format!("unknown argument {other}").into()),
        }
    }
    Ok(args)
}

fn secs(t: Instant) -> String {
    format!("{:.2} s", t.elapsed().as_secs_f64())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = parse_args()?;
    let mut rng = ChaCha20Rng::from_rng(OsRng)?;
    let machine = PowChain::new(args.difficulty);
    println!(
        "proof-of-work chain: {} blocks, {} leading zero bits per header ({} threads)",
        args.blocks,
        args.difficulty,
        std::thread::available_parallelism().map_or(1, |n| n.get())
    );

    let t = Instant::now();
    let prover = match &args.keys {
        Some(path) if std::path::Path::new(path).exists() => {
            let prover = Prover::read_keys(machine, BufReader::new(File::open(path)?))?;
            println!("keys      read from {path} in {}", secs(t));
            prover
        }
        _ => {
            let prover = Prover::setup(machine, &mut rng)?;
            println!("keys      generated in {}", secs(t));
            if let Some(path) = &args.keys {
                prover.write_keys(BufWriter::new(File::create(path)?))?;
                println!("          written to {path}");
            }
            prover
        }
    };
    let verifier = prover.verifier();

    let mut chain: Chain<_> = prover.genesis();
    for i in 1..=args.blocks {
        let t = Instant::now();
        let block = prover.machine().mine(&chain.state, TickFr::from(i));
        let mined = secs(t);

        let t = Instant::now();
        chain = prover.extend(&chain, &block, &mut rng)?;
        let proved = secs(t);

        let t = Instant::now();
        verifier.verify(&chain)?;
        println!(
            "block {i:>3} mined in {mined} (nonce {}), proved in {proved}, verified in {:.1} ms",
            block.nonce,
            t.elapsed().as_secs_f64() * 1e3
        );
    }

    println!(
        "chain at height {} has a {}-byte proof (serialized with its state: {} bytes)",
        chain.state.height,
        proof_size(),
        chain.to_bytes().len()
    );

    // The proof is bound to its state: any other state is rejected.
    let mut forged = chain.clone();
    forged.state.height += 1;
    assert!(verifier.verify(&forged).is_err());
    forged = chain.clone();
    forged.state.head = prover.machine().genesis().head;
    assert!(verifier.verify(&forged).is_err());
    println!("forged states (wrong height, wrong head) are rejected");
    Ok(())
}
