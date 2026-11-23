import Feit.ConductorWidthUnitaryCBlocks
import Feit.ConductorWidthUnitaryCShape
import Feit.ConductorWidthUnitaryCanonC
import Feit.ConductorWidthUnitaryIrrProd
import Feit.ConductorWidthUnitaryKappaOuter
import Mathlib.Algebra.Group.Nat.Even

/-! Identification of the exceptional central label for the actual canonical
symplectic Weil representation. Its parity-plus determinant is computed on
the actual central projector blocks. Normalization then forces the full
central determinant to be one, and the product of all central characters
identifies the unique smaller block with the quadratic character. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitaryCanonical
open ConductorWidthUnitary ConductorWidthWeil ConductorWidthUnitaryCentralAny
open ConductorWidthUnitaryCBlocks ConductorWidthUnitaryHeisenberg
variable (q : ℕ) [Fact q.Prime]
local instance canonicalDetIrrFinite : Fintype (Irr (normOne q)) := Fintype.ofFinite _

def centralRank (hq : Admissible q) (η : Irr (normOne q)) : ℕ :=
  Module.finrank ℂ (Block (sympWeilRestriction q hq) (scalarHom q)
    (scalarHom_injective q) η)

theorem centralRank_eq (hq : Admissible q) (η : Irr (normOne q)) :
    (centralRank q hq η : ℤ) = multiplicity q hq η :=
  block_rank (sympWeilRestriction q hq) (scalarHom q) (scalarHom_injective q)
    (scalarHom_range_central q) η

theorem small_rank (hq : Admissible q) :
    centralRank q hq (smallLabel q hq) = q * (q - 1) := by
  have h := centralRank_eq q hq (smallLabel q hq)
  rw [small_multiplicity] at h
  have hq1 : 1 ≤ q := le_trans (by norm_num) (admissible_ge_three hq)
  exact_mod_cast (show (centralRank q hq (smallLabel q hq) : ℤ) = (q * (q - 1) : ℕ) by
    rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    exact h)

theorem other_rank (hq : Admissible q) (η : Irr (normOne q)) (hη : η ≠ smallLabel q hq) :
    centralRank q hq η = q * (q - 1) + 1 := by
  have h := centralRank_eq q hq η
  rw [other_multiplicity q hq η hη] at h
  have hq1 : 1 ≤ q := le_trans (by norm_num) (admissible_ge_three hq)
  exact_mod_cast (show (centralRank q hq η : ℤ) = (q * (q - 1) + 1 : ℕ) by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    exact h)

theorem central_negation (hq : Admissible q) :
    centralRepresentation q hq (normOneNegation q) = -actualParity q hq := by
  change sympWeilRepresentation q hq (unitarySymp q (scalarHom q (normOneNegation q))) = _
  rw [unitarySymp_negation, sympWeilRepresentation_negation]

theorem smallLabel_negation (hq : Admissible q) : smallLabel q hq (normOneNegation q) = 1 :=
  small_label_value_one_of_parity (centralRepresentation q hq) (smallLabel q hq)
    ((q : ℤ) * (q - 1)) (small_multiplicity q hq) (other_multiplicity q hq)
    (normOneNegation q) (normOneNegation_ne_one q hq) (actualParity q hq)
    (central_negation q hq) (actualParity_trace q hq)

theorem fillScalar_negation (z : normOne q) (η : Irr (normOne q)) :
    fillScalar (normOneNegation q) z η =
      if η (normOneNegation q) ≠ 1 then η z else 1 := by
  obtain h | h := irr_negation_value q η
  · rw [fillScalar, h, if_neg (not_not_intro rfl)]
    ring
  · have hn : η (normOneNegation q) ≠ 1 := by rw [h]; norm_num
    rw [fillScalar, h, if_pos (by norm_num : (-1 : ℂ) ≠ 1)]
    ring

theorem central_plus_determinant (hq : Admissible q) (z : normOne q) :
    LinearMap.det (plusFill (actualParity q hq) (sympWeilRestriction q hq (scalarHom q z))) = 1 := by
  rw [ConductorWidthUnitaryCBlocks.determinant_plusFill
    (sympWeilRestriction q hq) (scalarHom q) (scalarHom_injective q)
    (scalarHom_range_central q) (normOneNegation q) (actualParity q hq)
    (central_negation q hq) z]
  change (∏ η : Irr (normOne q), (fillScalar (normOneNegation q) z η) ^ centralRank q hq η) = 1
  calc
    _ = ∏ η : Irr (normOne q), if η (normOneNegation q) ≠ 1
        then (η z) ^ (q * (q - 1) + 1) else 1 := by
      apply Finset.prod_congr rfl
      intro η _
      rw [fillScalar_negation]
      by_cases he : η (normOneNegation q) ≠ 1
      · rw [if_pos he, if_pos he, other_rank q hq η]
        intro hh
        subst η
        exact he (smallLabel_negation q hq)
      · rw [if_neg he, if_neg he, one_pow]
    _ = (∏ η ∈ (Finset.univ : Finset (Irr (normOne q))).filter
        (fun η => η (normOneNegation q) ≠ 1), η z) ^ (q * (q - 1) + 1) := by
      rw [← Finset.prod_filter, Finset.prod_pow]
    _ = 1 := by rw [irr_odd_product q hq, one_pow]

theorem central_determinant (hq : Admissible q) (z : normOne q) :
    LinearMap.det (sympWeilRestriction q hq (scalarHom q z)) = 1 := by
  have hn := (parityNormalized_iff_polynomial (actualParity q hq) (actualParity_square q hq)
    ((sympWeilRepresentation q hq).asGroupHom (unitarySymp q (scalarHom q z)))
    (sympWeilRepresentation_commute q hq _)).mp (sympWeilRepresentation_normalized q hq _)
  change LinearMap.det (plusFill (actualParity q hq) (sympWeilRestriction q hq (scalarHom q z))) ^ 2 =
    LinearMap.det (sympWeilRestriction q hq (scalarHom q z)) at hn
  rw [central_plus_determinant, one_pow] at hn
  exact hn.symm

theorem determinant_defect (hq : Admissible q) (z : normOne q) :
    LinearMap.det (sympWeilRestriction q hq (scalarHom q z)) * smallLabel q hq z =
      (∏ η : Irr (normOne q), η z) ^ (q * (q - 1) + 1) := by
  rw [ConductorWidthUnitaryCBlocks.determinant_scalar
    (sympWeilRestriction q hq) (scalarHom q) (scalarHom_injective q) (scalarHom_range_central q)]
  change (∏ η : Irr (normOne q), (η z) ^ centralRank q hq η) * smallLabel q hq z = _
  have hs : (∏ η : Irr (normOne q), if η = smallLabel q hq then η z else 1) = smallLabel q hq z := by
    simp
  rw [← hs, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro η _
  by_cases he : η = smallLabel q hq
  · subst η
    rw [if_pos rfl, small_rank, pow_succ]
  · rw [if_neg he, mul_one, other_rank q hq η he]

theorem smallLabel_apply (hq : Admissible q) (z : normOne q) :
    smallLabel q hq z = (centralQuadratic q hq z : ℂ) := by
  have hd := determinant_defect q hq z
  rw [central_determinant, one_mul, irr_all_product] at hd
  have hs : (centralQuadratic q hq z : ℂ)^2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (centralQuadratic_sq q hq z)
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self q
  rw [hd, hk, ← two_mul, pow_succ, pow_mul, hs, one_pow, one_mul]

theorem smallLabel_eq_kappa (hq : Admissible q) : smallLabel q hq = kappaIrr q hq := by
  apply Irr.ext
  intro z
  rw [smallLabel_apply, kappaIrr_apply]

theorem kappa_multiplicity (hq : Admissible q) :
    multiplicity q hq (kappaIrr q hq) = (q : ℤ) * (q - 1) := by
  rw [← smallLabel_eq_kappa]
  exact small_multiplicity q hq

end Feit.ConductorWidthUnitaryCanonical



