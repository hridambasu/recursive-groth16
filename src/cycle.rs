//! The MNT4-298 / MNT6-298 cycle.
//!
//! The two curves form a *cycle*: the scalar field of each is the base field
//! of the other. A circuit over one curve's scalar field can therefore do the
//! other curve's group arithmetic natively, and in particular verify the other
//! curve's Groth16 proofs. Following Coda, the curves are called **Tick** and
//! **Tock**:
//!
//! | name | curve     | proves         | its circuits are over | verifies proofs of |
//! |------|-----------|----------------|-----------------------|--------------------|
//! | Tick | MNT4-298  | step circuits  | [`TickFr`] = Fq(Tock) | Tock               |
//! | Tock | MNT6-298  | wrap circuits  | [`TockFr`] = Fq(Tick) | Tick               |

use ark_ff::PrimeField;

/// The curve of step proofs (MNT4-298).
pub type Tick = ark_mnt4_298::MNT4_298;

/// The curve of wrap proofs (MNT6-298).
pub type Tock = ark_mnt6_298::MNT6_298;

/// Scalar field of [`Tick`]: the field step circuits are written over. It is
/// also the base field of [`Tock`].
pub type TickFr = ark_mnt4_298::Fr;

/// Scalar field of [`Tock`]: the field wrap circuits are written over. It is
/// also the base field of [`Tick`].
pub type TockFr = ark_mnt6_298::Fr;

/// Re-encodes a [`TickFr`] element as the [`TockFr`] element with the same
/// integer value.
///
/// The Tick modulus is smaller than the Tock modulus, so every canonical Tick
/// scalar is also a canonical Tock scalar and the map is injective. Wrap
/// proofs carry the step instance in this form.
pub fn tick_to_tock(x: TickFr) -> TockFr {
    TockFr::from_bigint(x.into_bigint()).expect("the Tick modulus is below the Tock modulus")
}

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{BigInteger, UniformRand};

    #[test]
    fn fields_form_a_cycle() {
        // These only compile if the types are identical.
        let _: fn(ark_mnt6_298::Fq) -> TickFr = |x| x;
        let _: fn(ark_mnt4_298::Fq) -> TockFr = |x| x;
        assert!(TickFr::MODULUS < TockFr::MODULUS);
        assert_eq!(TickFr::MODULUS_BIT_SIZE, TockFr::MODULUS_BIT_SIZE);
    }

    #[test]
    fn tick_to_tock_preserves_the_integer() {
        let mut rng = ark_std::test_rng();
        for _ in 0..32 {
            let x = TickFr::rand(&mut rng);
            assert_eq!(
                tick_to_tock(x).into_bigint().to_bytes_le(),
                x.into_bigint().to_bytes_le()
            );
        }
        let max = -TickFr::from(1u64);
        assert_eq!(tick_to_tock(max).into_bigint(), max.into_bigint());
    }
}
