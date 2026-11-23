import Feit.E6ZeroGeneratorPhaseR54

/-! EZ6-2/3/5 uses the phase selected from the SAME X and the literal
value of the SAME conjugated d0. The Lang value is d0^(-m*j), so its
conjugate power is d^(m*j), not an unrelated scalar or untransported d0.
The actual torus dictionary supplies the displayed value of d; this
module derives the required power of the constructed carrier value. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroPrescribedPowerR55

/-- The selected root power satisfies the original finite-carrier power
relation, including the trivial dyadic factor a=0. -/
theorem prescribed_power
    {L : Type*} [Group L] (lam : L →* ℂˣ) (d : L)
    (a : ℕ) {B : ℕ} [NeZero B]
    {zeta : cyclotomicClosure} (hzeta : IsPrimitiveRoot zeta (B * 2 ^ a))
    (hvalue : lam d =
      (Units.map cyclotomicClosure.subtype.toMonoidHom
        (CyclicNormReturnExponent.rootUnit a hzeta)) ^ (2 ^ a))
    (m : ℕ) (j : Fin (2 ^ a)) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a hzeta ^ j.val)) ^ (m * 2 ^ a) =
        lam (d ^ (m * j.val)) := by
  rw [map_pow,map_pow,hvalue,← pow_mul,← pow_mul]
  congr 1
  ac_rfl

/-- The base extension has the identical prescribed power, because its
restriction to L is the actual transported lam. -/
theorem prescribed_base_power
    {G : Type*} [Group G] (L Delta : Subgroup G)
    (lam : L →* ℂˣ) (beta : (L ⊔ Delta : Subgroup G) →* ℂˣ)
    (hbeta : ∀ l : L, beta (Subgroup.inclusion le_sup_left l) = lam l)
    (d : L) (a : ℕ) {B : ℕ} [NeZero B]
    {zeta : cyclotomicClosure} (hzeta : IsPrimitiveRoot zeta (B * 2 ^ a))
    (hvalue : lam d =
      (Units.map cyclotomicClosure.subtype.toMonoidHom
        (CyclicNormReturnExponent.rootUnit a hzeta)) ^ (2 ^ a))
    (m : ℕ) (j : Fin (2 ^ a)) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a hzeta ^ j.val)) ^ (m * 2 ^ a) =
        beta (Subgroup.inclusion le_sup_left (d ^ (m * j.val))) := by
  rw [hbeta]
  exact prescribed_power lam d a hzeta hvalue m j

end Feit.E6ZeroPrescribedPowerR55
