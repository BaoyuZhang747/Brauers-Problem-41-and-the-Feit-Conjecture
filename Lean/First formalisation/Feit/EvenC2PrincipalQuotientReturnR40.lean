import Feit.EvenC2PrincipalPhaseR40
import Feit.CyclicAutomorphismAmbient

/-! The literal principal phase supplies a line on the actual cyclic quotient.
Its generator value is derived from the original automorphism order and the
calculated phase power. The same coefficient operator then has that response.
No quotient line, extension, or character return is assumed as an input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.EvenC2PrincipalQuotientReturnR40
open CyclicAutomorphismAmbient EvenC2PrincipalPhaseR40

/-- Construct the actual quotient line and retain the SAME normalized operator. -/
theorem exists_quotient_return {G V Ω : Type*} [Group G]
    [AddCommGroup V] [Module ℚ V] [Field Ω] [CharZero Ω] [Algebra ℚ Ω]
    (phi : MulAut G) (f : ℕ) (horder : orderOf phi = 2*f)
    (i : Ω) (hi : i^2 = -1) (zeta : Ωˣ) (hz : (zeta : Ω)^2 = i)
    (sigma : Ω ≃ₐ[ℚ] Ω) (hfix : sigma i = i)
    (C : (Module.End ℚ V)ˣ) :
    ∃ nu : Ambient phi ⧸ normal phi →* Ωˣ,
      (nu (generator phi) : Ω) =
        sigma ((zeta : Ω)^(f+1)) / (zeta : Ω)^(f+1) ∧
      ∀ x : Ω ⊗[ℚ] V,
        ScalarNormalizedBaseChangeR29.coefficientEquiv sigma
          ((ScalarNormalizedBaseChangeR29.normalized
            (normalizingPhase i hi zeta f) C).val x) =
        (nu (generator phi) : Ω) •
          (ScalarNormalizedBaseChangeR29.normalized
            (normalizingPhase i hi zeta f) C).val
              (ScalarNormalizedBaseChangeR29.coefficientEquiv sigma x) := by
  let r : Ωˣ := Units.map sigma.toMonoidHom (zeta^(f+1)) / zeta^(f+1)
  have hr : (r : Ω) = sigma ((zeta : Ω)^(f+1)) / (zeta : Ω)^(f+1) := by
    simp only [r, Units.val_div_eq_div_val, Units.coe_map, Units.val_pow_eq_pow_val] <;> rfl
  have hi0 : i ≠ 0 := by
    rw [← hz]
    exact pow_ne_zero _ zeta.ne_zero
  have hp : r^(2*f) = 1 := by
    apply Units.ext
    change (r : Ω)^(2*f) = 1
    rw [hr]
    rw [div_pow, ← map_pow]
    simp only [(phase_powers i hi zeta hz f).2, map_pow, hfix]
    exact div_self (pow_ne_zero _ hi0)
  have hdvd : orderOf r ∣ orderOf (generator phi) := by
    rw [generator_order, horder]
    exact orderOf_dvd_of_pow_eq_one hp
  let nu := monoidHomOfForallMemZpowers (generator_spans phi) (g' := r) hdvd
  have hnu : nu (generator phi) = r :=
    monoidHomOfForallMemZpowers_apply_gen _ _
  refine ⟨nu, ?_, ?_⟩
  · rw [hnu]
    exact hr
  · intro x
    rw [hnu, hr]
    exact coefficient_normalized f i hi zeta C sigma hfix x

end Feit.EvenC2PrincipalQuotientReturnR40
