import Feit.ConductorWidthCentralProducts
import Feit.OrdinaryAbelianCharacterLinesR12
import Feit.OrdinaryCharacterAction

/-! The proved dual-character products in the actual Irr indexing used by
the central projectors, together with the two possible values on negation. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidthUnitary
open ConductorWidthUnitaryHeisenberg OrdinaryAbelianCharacterLinesR12

variable (q : ℕ) [Fact q.Prime]
local instance irrProductIrrFinite : Fintype (Irr (normOne q)) := Fintype.ofFinite _
local instance irrProductLinesFinite : Fintype (normOne q →* ℂˣ) := Fintype.ofFinite _

theorem normOneNegation_ne_one (hq : Admissible q) : normOneNegation q ≠ 1 := by
  intro he
  have hv := congrArg (fun z : normOne q => (z.val : QuadraticField q)) he
  change (-1 : QuadraticField q) = 1 at hv
  apply two_ne_zero q hq
  linear_combination -hv

theorem irr_negation_value (η : Irr (normOne q)) :
    η (normOneNegation q) = 1 ∨ η (normOneNegation q) = -1 := by
  have hn : (normOneNegation q)^2 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (-1 : QuadraticField q)^2 = 1
    ring
  have h := congrArg (fun z : normOne q => ((characterEquiv (normOne q) η) z : ℂ)) hn
  simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one,
    characterEquiv_apply] at h
  exact sq_eq_one_iff.mp h

theorem irr_all_product (hq : Admissible q) (z : normOne q) :
    (∏ η : Irr (normOne q), η z) = (centralQuadratic q hq z : ℂ) := by
  calc
    _ = ∏ η : Irr (normOne q), ((characterEquiv (normOne q) η) z : ℂ) := by
      simp only [characterEquiv_apply]
    _ = ∏ χ : normOne q →* ℂˣ, (χ z : ℂ) :=
      Equiv.prod_comp (characterEquiv (normOne q)) (fun χ => (χ z : ℂ))
    _ = _ := by
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) (central_characters_product_apply q hq z)

theorem irr_odd_product (hq : Admissible q) (z : normOne q) :
    (∏ η ∈ (Finset.univ : Finset (Irr (normOne q))).filter
      (fun η => η (normOneNegation q) ≠ 1), η z) = 1 := by
  have he (η : Irr (normOne q)) :
      (characterEquiv (normOne q) η) (normOneNegation q) ≠ 1 ↔ η (normOneNegation q) ≠ 1 := by
    constructor
    · intro h hn
      apply h
      apply Units.ext
      simpa only [characterEquiv_apply, Units.val_one] using hn
    · intro h hn
      apply h
      simpa only [characterEquiv_apply, Units.val_one] using congrArg Units.val hn
  rw [Finset.prod_filter]
  calc
    _ = ∏ η : Irr (normOne q), if (characterEquiv (normOne q) η) (normOneNegation q) ≠ 1
        then ((characterEquiv (normOne q) η) z : ℂ) else 1 := by
      simp only [he, characterEquiv_apply]
    _ = ∏ χ : normOne q →* ℂˣ, if χ (normOneNegation q) ≠ 1 then (χ z : ℂ) else 1 :=
      Equiv.prod_comp (characterEquiv (normOne q)) (fun χ => if χ (normOneNegation q) ≠ 1 then (χ z : ℂ) else 1)
    _ = _ := by
      rw [← Finset.prod_filter]
      simpa using congrArg (fun u : ℂˣ => (u : ℂ)) (central_odd_characters_product_apply q hq z)

end Feit.ConductorWidthUnitary

