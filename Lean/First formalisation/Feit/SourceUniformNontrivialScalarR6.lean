import Feit.SourceUniformScalarChoiceR6
import Feit.SourceUniformScalarArithmeticR6
import Feit.ActualSourceScalarLabelsR5
import Feit.DeterminantScalarTorusR5

/-! Actual nonidentity scalar choices for the remaining general conductor.
The scalar has exact gcd order and k-th power one in the original finite
field units or quadratic norm-one subgroup. Nonidentity follows from the
reduced conductor being greater than two; it is not an extra premise. -/

noncomputable section
namespace Feit.SourceUniformNontrivialScalarR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 SourceUniformScalarChoiceR6
open SourceUniformScalarArithmeticR6 ActualSourceScalarLabelsR5
open DeterminantScalarTorusR5 CenteredUnitaryScalarCentralizerR3

theorem gcd_gt_one_of_reduced_gt_two (k N : ℕ) (b : ℤ)
    (hr : 2 < Nat.gcd k N / Nat.gcd (Nat.gcd k N) b.natAbs) : 1 < Nat.gcd k N := by
  have hd := Nat.div_le_self (Nat.gcd k N) (Nat.gcd (Nat.gcd k N) b.natAbs)
  omega

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

include F p ψ in
theorem scalar_choice_transport {A : Type*} [Group A]
    (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
    (e : A ≃* fixedTorus φ 1) (k : ℕ) (hg : 1 < Nat.gcd k (Q - 1).natAbs) :
    ∃ x : A, x ≠ 1 ∧ x ^ k = 1 ∧ orderOf (e x).val = Nat.gcd k (Q - 1).natAbs := by
  obtain ⟨c, hc, hk⟩ := exists_gcd_scalar F L p ψ φ Q hφ hQ k
  let x := e.symm c
  have he : e x = c := e.apply_symm_apply c
  refine ⟨x, ?_, ?_, ?_⟩
  · intro hx
    have hc1 : c = 1 := by rw [← he, hx, map_one]
    have hco : orderOf c.val = 1 := by simp [hc1]
    omega
  · apply e.injective
    rw [map_pow, map_one, he]
    exact Subtype.ext hk
  · rw [he]
    exact hc

include p ψ in
theorem linear_exists (k : ℕ) (b : ℤ)
    (hr : 2 < Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) b.natAbs) :
    ∃ x : Fˣ, x ≠ 1 ∧ x ^ k = 1 ∧
      orderOf (linearUnitsEquiv F L x).val = Nat.gcd k (Nat.card F - 1) := by
  have hg := gcd_gt_one_of_reduced_gt_two k (Nat.card F - 1) b hr
  simpa only [linear_signed_modulus F, one_mul, Int.natAbs_natCast] using
    scalar_choice_transport F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (linearUnitsEquiv F L) k
      (by simpa only [linear_signed_modulus F, one_mul, Int.natAbs_natCast] using hg)

include p ψ in
theorem unitary_exists (K : Type*) [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (k : ℕ) (b : ℤ)
    (hr : 2 < Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) b.natAbs) :
    ∃ x : normOneUnits F K hquad, x ≠ 1 ∧ x ^ k = 1 ∧
      orderOf (unitaryUnitsEquiv F L K hquad e x).val = Nat.gcd k (Nat.card F + 1) := by
  have hg := gcd_gt_one_of_reduced_gt_two k (Nat.card F + 1) b hr
  simpa only [unitary_signed_modulus F, neg_one_mul, Int.natAbs_neg, Int.natAbs_natCast] using
    scalar_choice_transport F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (unitaryUnitsEquiv F L K hquad e) k
      (by simpa only [unitary_signed_modulus F, neg_one_mul, Int.natAbs_neg,
        Int.natAbs_natCast] using hg)

end Feit.SourceUniformNontrivialScalarR6
