//! In-circuit verifier for gammaless Groth16.
//!
//! [`verify`] checks a proof over a curve `E` inside a circuit over `E`'s base
//! field, the way `groth16_ver.ml` did in Coda: one batched Miller loop over
//!
//! ```text
//! (A, B),  (−Σ xᵢ·Lᵢ, G2 generator),  (−C, [δ]₂)
//! ```
//!
//! followed by one final exponentiation, compared against the precomputed
//! `e(α, β)`.
//!
//! Proof elements are allocated with full validity checks. A and C must lie on
//! the curve (the G1 groups here have cofactor 1, so that is enough), and B
//! must lie in the prime-order subgroup of G2. The subgroup check is done here
//! rather than by `ark-r1cs-std`, whose witness allocation leaves it out for
//! the G2 groups of both MNT-298 curves.

use super::{ConstraintF, Proof, VerifyingKey};
use ark_ec::{
    pairing::Pairing,
    short_weierstrass::{Affine as SWAffine, SWCurveConfig},
    AffineRepr, CurveConfig,
};
use ark_ff::{BitIteratorBE, Field, One, PrimeField, Zero};
use ark_r1cs_std::{
    alloc::{AllocVar, AllocationMode},
    boolean::Boolean,
    convert::ToConstraintFieldGadget,
    eq::EqGadget,
    fields::{fp::FpVar, FieldOpsBounds, FieldVar},
    groups::{
        curves::short_weierstrass::{non_zero_affine::NonZeroAffineVar, ProjectiveVar},
        CurveVar,
    },
    pairing::PairingVar,
};
use ark_relations::{
    gr1cs::{ConstraintSystemRef, Namespace, SynthesisError},
    ns,
};
use ark_std::borrow::Borrow;

/// A pairing-friendly curve whose Groth16 proofs can be verified inside a
/// circuit over its base field.
pub trait RecursionCurve: Pairing {
    /// The pairing gadget over `ConstraintF<Self>`.
    type PairingVar: PairingVar<Self>;

    /// Allocates a G1 element and enforces that it is a point of the
    /// prime-order subgroup.
    fn new_g1_checked(
        cs: impl Into<Namespace<ConstraintF<Self>>>,
        f: impl FnOnce() -> Result<Self::G1Affine, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<G1Var<Self>, SynthesisError>;

    /// Allocates a G2 element and enforces that it is a point of the
    /// prime-order subgroup.
    fn new_g2_checked(
        cs: impl Into<Namespace<ConstraintF<Self>>>,
        f: impl FnOnce() -> Result<Self::G2Affine, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<G2Var<Self>, SynthesisError>;
}

/// G1 variable of a [`RecursionCurve`].
pub type G1Var<E> = <<E as RecursionCurve>::PairingVar as PairingVar<E>>::G1Var;
/// G2 variable of a [`RecursionCurve`].
pub type G2Var<E> = <<E as RecursionCurve>::PairingVar as PairingVar<E>>::G2Var;
/// Target-group variable of a [`RecursionCurve`].
pub type GTVar<E> = <<E as RecursionCurve>::PairingVar as PairingVar<E>>::GTVar;

macro_rules! mnt_recursion_curve {
    ($curve:ty, $krate:ident, $g2_field_var:ty) => {
        impl RecursionCurve for $curve {
            type PairingVar = $krate::constraints::PairingVar;

            fn new_g1_checked(
                cs: impl Into<Namespace<ConstraintF<Self>>>,
                f: impl FnOnce() -> Result<Self::G1Affine, SynthesisError>,
                mode: AllocationMode,
            ) -> Result<G1Var<Self>, SynthesisError> {
                new_subgroup_point::<$krate::g1::Config, FpVar<$krate::Fq>>(cs, f, mode)
            }

            fn new_g2_checked(
                cs: impl Into<Namespace<ConstraintF<Self>>>,
                f: impl FnOnce() -> Result<Self::G2Affine, SynthesisError>,
                mode: AllocationMode,
            ) -> Result<G2Var<Self>, SynthesisError> {
                new_subgroup_point::<$krate::g2::Config, $g2_field_var>(cs, f, mode)
            }
        }
    };
}

mnt_recursion_curve!(
    ark_mnt4_298::MNT4_298,
    ark_mnt4_298,
    ark_mnt4_298::constraints::Fq2Var
);
mnt_recursion_curve!(
    ark_mnt6_298::MNT6_298,
    ark_mnt6_298,
    ark_mnt6_298::constraints::Fq3Var
);

/// A Groth16 proof as circuit variables.
pub struct ProofVar<E: RecursionCurve> {
    /// `A`, in G1.
    pub a: G1Var<E>,
    /// `B`, in G2.
    pub b: G2Var<E>,
    /// `C`, in G1.
    pub c: G1Var<E>,
}

impl<E: RecursionCurve> AllocVar<Proof<E>, ConstraintF<E>> for ProofVar<E> {
    fn new_variable<T: Borrow<Proof<E>>>(
        cs: impl Into<Namespace<ConstraintF<E>>>,
        f: impl FnOnce() -> Result<T, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<Self, SynthesisError> {
        let cs = cs.into().cs();
        let proof = f().map(|p| p.borrow().clone());
        let (a, b, c) = match &proof {
            Ok(p) => (Ok(p.a), Ok(p.b), Ok(p.c)),
            Err(e) => (Err(*e), Err(*e), Err(*e)),
        };
        Ok(Self {
            a: E::new_g1_checked(ns!(cs, "a"), || a, mode)?,
            b: E::new_g2_checked(ns!(cs, "b"), || b, mode)?,
            c: E::new_g1_checked(ns!(cs, "c"), || c, mode)?,
        })
    }
}

/// A gammaless Groth16 verifying key as circuit variables.
pub struct VerifyingKeyVar<E: RecursionCurve> {
    /// `e(α, β)`.
    pub alpha_beta: GTVar<E>,
    /// `[δ]₂`.
    pub delta: G2Var<E>,
    /// Input commitments `L₀..Lₙ`.
    pub query: Vec<G1Var<E>>,
}

impl<E: RecursionCurve> VerifyingKeyVar<E>
where
    G1Var<E>: ToConstraintFieldGadget<ConstraintF<E>>,
    G2Var<E>: ToConstraintFieldGadget<ConstraintF<E>>,
    GTVar<E>: ToConstraintFieldGadget<ConstraintF<E>>,
{
    /// In-circuit counterpart of [`VerifyingKey::to_field_elements`].
    pub fn to_field_elements(&self) -> Result<Vec<FpVar<ConstraintF<E>>>, SynthesisError> {
        let mut out = Vec::new();
        for l in &self.query {
            out.extend(l.to_constraint_field()?);
        }
        out.extend(self.delta.to_constraint_field()?);
        out.extend(self.alpha_beta.to_constraint_field()?);
        Ok(out)
    }
}

impl<E: RecursionCurve> AllocVar<VerifyingKey<E>, ConstraintF<E>> for VerifyingKeyVar<E> {
    /// Allocates the key. Points are checked to be on their curves but not to
    /// be in their subgroups: a key is either a constant or, as in the step
    /// circuit, a witness bound to a trusted key by a hash.
    fn new_variable<T: Borrow<VerifyingKey<E>>>(
        cs: impl Into<Namespace<ConstraintF<E>>>,
        f: impl FnOnce() -> Result<T, SynthesisError>,
        mode: AllocationMode,
    ) -> Result<Self, SynthesisError> {
        let cs = cs.into().cs();
        let vk = f()?;
        let vk = vk.borrow();
        let alpha_beta =
            GTVar::<E>::new_variable(ns!(cs, "alpha_beta"), || Ok(vk.alpha_beta.0), mode)?;
        let delta = G2Var::<E>::new_variable_omit_prime_order_check(
            ns!(cs, "delta"),
            || Ok(vk.delta_g2.into_group()),
            mode,
        )?;
        let query = vk
            .query
            .iter()
            .map(|l| {
                G1Var::<E>::new_variable_omit_prime_order_check(
                    ns!(cs, "query"),
                    || Ok(l.into_group()),
                    mode,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            alpha_beta,
            delta,
            query,
        })
    }
}

/// Verifies `proof` against `vk` for public inputs given as little-endian
/// bits, one vector per input.
///
/// Returns a [`Boolean`] rather than enforcing the result, so a caller can
/// accept a failed check in a base case. Each input's bits must encode an
/// integer below the scalar field modulus of `E`.
pub fn verify<E: RecursionCurve>(
    vk: &VerifyingKeyVar<E>,
    inputs: &[Vec<Boolean<ConstraintF<E>>>],
    proof: &ProofVar<E>,
) -> Result<Boolean<ConstraintF<E>>, SynthesisError> {
    assert_eq!(
        inputs.len() + 1,
        vk.query.len(),
        "wrong number of public inputs"
    );

    let mut acc = vk.query[0].clone();
    for (bits, l) in inputs.iter().zip(&vk.query[1..]) {
        acc += l.scalar_mul_le(bits.iter())?;
    }

    type P<E> = <E as RecursionCurve>::PairingVar;
    let generator = <P<E> as PairingVar<E>>::G2PreparedVar::new_constant(
        ConstraintSystemRef::None,
        E::G2Prepared::from(E::G2Affine::generator()),
    )?;
    let miller = P::<E>::miller_loop(
        &[
            P::<E>::prepare_g1(&proof.a)?,
            P::<E>::prepare_g1(&acc.negate()?)?,
            P::<E>::prepare_g1(&proof.c.negate()?)?,
        ],
        &[
            P::<E>::prepare_g2(&proof.b)?,
            generator,
            P::<E>::prepare_g2(&vk.delta)?,
        ],
    )?;
    P::<E>::final_exponentiation(&miller)?.is_eq(&vk.alpha_beta)
}

/// Allocates a short Weierstrass point from affine coordinates and enforces
/// that it lies in the prime-order subgroup.
///
/// Constants are trusted. For variables, the curve equation is enforced
/// (which also rules out the point at infinity, as only affine points can be
/// allocated); if the curve has a cofactor, [`enforce_prime_order`] follows.
fn new_subgroup_point<P, F>(
    cs: impl Into<Namespace<<P::BaseField as Field>::BasePrimeField>>,
    f: impl FnOnce() -> Result<SWAffine<P>, SynthesisError>,
    mode: AllocationMode,
) -> Result<ProjectiveVar<P, F>, SynthesisError>
where
    P: SWCurveConfig,
    F: FieldVar<P::BaseField, <P::BaseField as Field>::BasePrimeField>,
    for<'a> &'a F: FieldOpsBounds<'a, P::BaseField, F>,
{
    let cs = cs.into().cs();
    // Honest proofs never contain the identity; reject it up front.
    let xy = f().and_then(|p| p.xy().ok_or(SynthesisError::Unsatisfiable));
    let x = F::new_variable(ns!(cs, "x"), || xy.map(|(x, _)| x), mode)?;
    let y = F::new_variable(ns!(cs, "y"), || xy.map(|(_, y)| y), mode)?;
    if mode != AllocationMode::Constant {
        let rhs = x.square()? * &x + &x * P::COEFF_A + P::COEFF_B;
        y.square()?.enforce_equal(&rhs)?;
        let cofactor_is_one =
            P::COFACTOR.first() == Some(&1) && P::COFACTOR[1..].iter().all(|l| *l == 0);
        if !cofactor_is_one {
            enforce_prime_order::<P, F>(&x, &y)?;
        }
    }
    Ok(ProjectiveVar::new(x, y, F::one()))
}

/// Enforces that the on-curve affine point `P = (x, y)` lies in the subgroup
/// of order `r`, by checking `(r − 1)·P = −P`.
///
/// The scalar multiplication uses affine formulas whose exceptional cases make
/// the constraints unsatisfiable rather than produce a wrong point. Doubling
/// proves `λ · 2y = 3x² + a`, which has no solution when `y = 0`, because a
/// non-singular curve has no point with `y = 0` and `3x² + a = 0`. Each
/// addition proves that the two x-coordinates differ. So if the constraints
/// hold, every intermediate value is the true multiple, `r·P = O`, and `P` is
/// in the `r`-torsion, which is the order-`r` subgroup because `r` does not
/// divide the cofactor.
///
/// An honest `P` never hits an exceptional case: after each doubling the
/// running multiple is `2k·P` with `2 ≤ 2k ≤ r − 1`, and `P` is added only
/// when `2k ≠ r − 1` (the last bit of `r − 1` is zero), so the two summands
/// never agree up to sign.
pub fn enforce_prime_order<P, F>(x: &F, y: &F) -> Result<(), SynthesisError>
where
    P: SWCurveConfig,
    F: FieldVar<P::BaseField, <P::BaseField as Field>::BasePrimeField>,
    for<'a> &'a F: FieldOpsBounds<'a, P::BaseField, F>,
{
    let r_minus_one = (-<P as CurveConfig>::ScalarField::one()).into_bigint();
    let base = NonZeroAffineVar::<P, F>::new(x.clone(), y.clone());
    let mut acc = base.clone();
    for bit in BitIteratorBE::without_leading_zeros(r_minus_one).skip(1) {
        acc = acc.double()?;
        if bit {
            acc = add_checked(&acc, &base)?;
        }
    }
    acc.x.enforce_equal(x)?;
    acc.y.enforce_equal(&y.negate()?)?;
    Ok(())
}

/// Affine addition that is unsatisfiable when `p = ±q`.
fn add_checked<P, F>(
    p: &NonZeroAffineVar<P, F>,
    q: &NonZeroAffineVar<P, F>,
) -> Result<NonZeroAffineVar<P, F>, SynthesisError>
where
    P: SWCurveConfig,
    F: FieldVar<P::BaseField, <P::BaseField as Field>::BasePrimeField>,
    for<'a> &'a F: FieldOpsBounds<'a, P::BaseField, F>,
{
    let dx = &q.x - &p.x;
    let cs = dx.cs().or(q.y.cs()).or(p.y.cs());
    // dx · dx_inv = 1 has no solution when dx = 0.
    let dx_inv = F::new_witness(ns!(cs, "dx_inv"), || {
        Ok(dx.value()?.inverse().unwrap_or_else(P::BaseField::zero))
    })?;
    dx_inv.mul_equals(&dx, &F::one())?;
    let lambda = (&q.y - &p.y) * &dx_inv;
    let x3 = lambda.square()? - &p.x - &q.x;
    let y3 = lambda * &(&p.x - &x3) - &p.y;
    Ok(NonZeroAffineVar::new(x3, y3))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`enforce_prime_order`] relies on `r` not dividing the cofactor.
    fn r_does_not_divide_cofactor<P: SWCurveConfig>() {
        let bytes: Vec<u8> = P::COFACTOR.iter().flat_map(|l| l.to_le_bytes()).collect();
        assert!(!P::ScalarField::from_le_bytes_mod_order(&bytes).is_zero());
    }

    #[test]
    fn g2_cofactors_are_coprime_to_r() {
        r_does_not_divide_cofactor::<ark_mnt4_298::g2::Config>();
        r_does_not_divide_cofactor::<ark_mnt6_298::g2::Config>();
    }

    #[test]
    fn g1_cofactors_are_one() {
        assert_eq!(ark_mnt4_298::g1::Config::COFACTOR, &[1]);
        assert_eq!(ark_mnt6_298::g1::Config::COFACTOR, &[1]);
    }
}
