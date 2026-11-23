import Feit.B3UnitaryEightOriginalR43
import Mathlib.FieldTheory.Finite.Trace

/-! Literal agreement with the third hyperbolic plane in b3_small_rank.tex
lines 777--785. In the p=3 modulo 8 branch, the determinant correction of
the actual order-eight multiplication matrix is exactly minus one. This
identifies the original constructor with the manuscript's minus-I plane;
it does not add an independent subgroup or field assumption. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryEightMinusPlaneR43
open Matrix
open scoped BigOperators

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Finite F] [Finite L]

theorem fourth_power (d : Lˣ) (hd : orderOf d = 8) : (d : L) ^ 4 = -1 := by
  have h8 : d ^ 8 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
  have h8L : (d : L) ^ 8 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun a : Lˣ => (a : L)) h8
  have hs : ((d : L) ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8L
  rcases sq_eq_one_iff.mp hs with he | he
  · have heU : d ^ 4 = 1 := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he)
    have hdiv := orderOf_dvd_of_pow_eq_one heU
    rw [hd] at hdiv
    exact False.elim ((show ¬ (8 : ℕ) ∣ 4 by decide) hdiv)
  · exact he

theorem norm_minus_one (p : ℕ) (hp : p.Prime)
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) (hp3 : p % 8 = 3)
    (d : Lˣ) (hd : orderOf d = 8) : Algebra.norm F (d : L) = -1 := by
  have hpower : d ^ (p + 1) = d ^ 4 := by
    rw [← pow_mod_orderOf d (p + 1), hd]
    congr 1
    omega
  have hpowerL : (d : L) ^ (p + 1) = (d : L) ^ 4 := by
    simpa only [Units.val_pow_eq_pow_val] using
      congrArg (fun a : Lˣ => (a : L)) hpower
  apply (algebraMap F L).injective
  rw [FiniteField.algebraMap_norm_eq_pow_sum,
    FiniteFieldMatrixCarrier.quadratic_finrank p hp hF hL, hF, map_neg, map_one]
  have hsum : (∑ i ∈ Finset.range 2, p ^ i) = p + 1 := by
    simp [Finset.sum_range_succ, Nat.add_comm]
  rw [hsum, hpowerL, fourth_power d hd]

theorem corrected_third_entry (p : ℕ) (hp : p.Prime)
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) (hp3 : p % 8 = 3)
    (basis : Module.Basis (Fin 2) F L) (d : Lˣ) (hd : orderOf d = 8) :
    B3UnitaryEightOriginalR43.correctedRegular basis d (Sum.inr 0) (Sum.inr 0) = -1 := by
  have hdet : (GeneralLinearGroup.det (FiniteFieldMatrixCarrier.regular basis d) : F) = -1 :=
    (FiniteFieldMatrixCarrier.regular_det basis d).trans (norm_minus_one p hp hF hL hp3 d hd)
  change ((GeneralLinearGroup.det (FiniteFieldMatrixCarrier.regular basis d))⁻¹ : Fˣ).val = -1
  simpa only [Units.val_inv_eq_inv_val, hdet, inv_neg, inv_one]

end Feit.B3UnitaryEightMinusPlaneR43
