//! Poseidon over the Tick scalar field, natively and in-circuit.
//!
//! Every hash starts with a domain tag, so a verifying-key digest, a step
//! instance, a genesis value and a block header can never collide with one
//! another. Each domain is always used with a fixed number of inputs.
//!
//! Parameters: width 5 (rate 4, capacity 1), S-box `x^5`, 8 full rounds and
//! 60 partial rounds, with round constants and MDS matrix from the Grain LFSR
//! of the Poseidon reference implementation. These are the round numbers the
//! Poseidon paper gives for 128-bit security at this width and S-box,
//! security margin included. `x^5` is a permutation of [`TickFr`] because
//! `gcd(5, r - 1) = 1`.

use crate::cycle::TickFr;
use ark_crypto_primitives::sponge::{
    constraints::CryptographicSpongeVar,
    poseidon::{
        constraints::PoseidonSpongeVar, find_poseidon_ark_and_mds, PoseidonConfig, PoseidonSponge,
    },
    CryptographicSponge,
};
use ark_ff::PrimeField;
use ark_r1cs_std::{
    fields::{fp::FpVar, FieldVar},
    GR1CSVar,
};
use ark_relations::gr1cs::SynthesisError;
use std::sync::OnceLock;

/// Number of full rounds.
pub const FULL_ROUNDS: usize = 8;
/// Number of partial rounds.
pub const PARTIAL_ROUNDS: usize = 60;
/// S-box exponent.
pub const ALPHA: u64 = 5;
/// Sponge rate, in field elements.
pub const RATE: usize = 4;

/// The Poseidon parameters, derived once on first use.
pub fn poseidon_config() -> &'static PoseidonConfig<TickFr> {
    static CONFIG: OnceLock<PoseidonConfig<TickFr>> = OnceLock::new();
    CONFIG.get_or_init(|| {
        let (ark, mds) = find_poseidon_ark_and_mds::<TickFr>(
            u64::from(TickFr::MODULUS_BIT_SIZE),
            RATE,
            FULL_ROUNDS as u64,
            PARTIAL_ROUNDS as u64,
            0,
        );
        PoseidonConfig::new(FULL_ROUNDS, PARTIAL_ROUNDS, ALPHA, mds, ark, RATE, 1)
    })
}

/// Domain tags. Each domain is used with a fixed number of inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Domain {
    /// Digest of a wrap verifying key.
    VerifyingKey = 1,
    /// Step instance: `H(vk_digest, state)`.
    Instance = 2,
    /// Genesis value of a state machine.
    Genesis = 3,
    /// Block header of the proof-of-work chain.
    BlockHeader = 4,
}

impl Domain {
    fn tag(self) -> TickFr {
        TickFr::from(self as u64)
    }
}

/// Hashes `inputs` under `domain`.
pub fn hash(domain: Domain, inputs: &[TickFr]) -> TickFr {
    let mut sponge = PoseidonSponge::new(poseidon_config());
    sponge.absorb(&domain.tag());
    sponge.absorb(&inputs);
    sponge.squeeze_field_elements::<TickFr>(1)[0]
}

/// In-circuit counterpart of [`hash`].
pub fn hash_var(domain: Domain, inputs: &[FpVar<TickFr>]) -> Result<FpVar<TickFr>, SynthesisError> {
    let mut sponge = PoseidonSpongeVar::new(inputs.cs(), poseidon_config());
    sponge.absorb(&FpVar::constant(domain.tag()))?;
    sponge.absorb(&inputs)?;
    Ok(sponge.squeeze_field_elements(1)?.remove(0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::UniformRand;
    use ark_r1cs_std::alloc::AllocVar;
    use ark_relations::gr1cs::ConstraintSystem;

    #[test]
    fn native_and_circuit_agree() {
        let mut rng = ark_std::test_rng();
        for len in [0, 1, 3, 4, 5, 9] {
            let inputs: Vec<TickFr> = (0..len).map(|_| TickFr::rand(&mut rng)).collect();
            let cs = ConstraintSystem::<TickFr>::new_ref();
            let vars = inputs
                .iter()
                .map(|x| FpVar::new_witness(cs.clone(), || Ok(*x)))
                .collect::<Result<Vec<_>, _>>()
                .unwrap();
            let out = hash_var(Domain::Instance, &vars).unwrap();
            assert_eq!(out.value().unwrap(), hash(Domain::Instance, &inputs));
            assert!(cs.is_satisfied().unwrap());
        }
    }

    #[test]
    fn domains_separate() {
        let x = [TickFr::from(7u64), TickFr::from(9u64)];
        assert_ne!(hash(Domain::Instance, &x), hash(Domain::BlockHeader, &x));
        assert_ne!(hash(Domain::Instance, &x), hash(Domain::Instance, &x[..1]));
    }

    #[test]
    fn s_box_is_a_permutation() {
        use ark_ff::{BigInteger, Field};
        // gcd(5, r - 1) = 1  <=>  5 does not divide r - 1 (5 is prime).
        let r_minus_one = (-TickFr::ONE).into_bigint();
        let rem = r_minus_one
            .to_bytes_be()
            .iter()
            .fold(0u64, |acc, byte| (acc * 256 + u64::from(*byte)) % ALPHA);
        assert_ne!(rem, 0);
    }
}
