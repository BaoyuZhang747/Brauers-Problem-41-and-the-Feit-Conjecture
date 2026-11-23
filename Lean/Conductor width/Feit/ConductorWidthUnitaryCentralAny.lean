import Feit.ConductorWidthUnitarySmall

/-! Actual abelian coefficients and moments for any representation. This
permits the canonical symplectic linearization to use the same proved
moment argument without identifying it with an earlier arbitrary choice. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidthUnitaryCentralAny
open ConductorWidthUnitary

variable {H V : Type} [Group H] [Finite H] [IsMulCommutative H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local instance anyCentralIrrFinite : Fintype (Irr H) := Fintype.ofFinite _

def coefficient (R : Representation ℂ H V) (η : Irr H) : ℤ :=
  OrdinaryVirtualExpansionR2.character R η

theorem coefficient_nonnegative (R : Representation ℂ H V) (η : Irr H) :
    0 ≤ coefficient R η := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ _

theorem coefficient_expansion (R : Representation ℂ H V) (z : H) :
    R.character z = ∑ η : Irr H, (coefficient R η : ℂ) * η z := by
  rw [← OrdinaryVirtualExpansionR2.character_values R]
  unfold VirtualCharacter.character
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

theorem coefficient_sum (R : Representation ℂ H V) :
    (∑ η : Irr H, coefficient R η) = (Module.finrank ℂ V : ℤ) := by
  have h := coefficient_expansion R 1
  have hd (η : Irr H) : η.degree = 1 := η.realization.degree_eq_one_of_isMulCommutative
  simp only [Representation.char_one, Irr.apply_one, hd, Nat.cast_one, mul_one] at h
  exact_mod_cast h.symm

theorem coefficient_square_sum (R : Representation ℂ H V) :
    characterInnerProduct R.character R.character =
      ((∑ η : Irr H, (coefficient R η)^2 : ℤ) : ℂ) := by
  have hv := virtual_pairing (OrdinaryVirtualExpansionR2.character R)
    (OrdinaryVirtualExpansionR2.character R)
  rw [OrdinaryVirtualExpansionR2.character_values,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hv
  simpa only [coefficient, pow_two] using hv

variable (q : ℕ) [Fact q.Prime]
local instance anyCentralNormOneFinite : Fintype (normOne q) := Fintype.ofFinite _

theorem normOne_square_moment (R : Representation ℂ (normOne q) V)
    (hprod : ∀ z, R.character z * R.character z⁻¹ = if z = 1 then (q : ℂ)^6 else 1) :
    (q + 1 : ℤ) * (∑ η : Irr (normOne q), (coefficient R η)^2) = (q : ℤ)^6 + q := by
  have hc : Fintype.card (normOne q) = q + 1 := by
    simpa only [Nat.card_eq_fintype_card] using normOne_card q
  have hs : (∑ z : normOne q, if z = 1 then (q : ℂ)^6 else 1) = (q : ℂ)^6 + q := by
    calc
      _ = ∑ z : normOne q, (1 + if z = 1 then (q : ℂ)^6 - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z = 1 <;> simp [hz]
      _ = _ := by simp [Finset.sum_add_distrib, hc]; ring
  have hp : (q + 1 : ℂ) * characterInnerProduct R.character R.character = (q : ℂ)^6 + q := by
    unfold characterInnerProduct
    rw [Subsingleton.elim (Fintype.ofFinite (normOne q)) (inferInstance : Fintype (normOne q))]
    simp_rw [hprod]
    rw [hs, normOne_card, Nat.cast_add, Nat.cast_one]
    have hn : (q + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
    field_simp
  rw [coefficient_square_sum] at hp
  exact_mod_cast hp

theorem normOne_pattern (R : Representation ℂ (normOne q) V)
    (hdim : Module.finrank ℂ V = q^3)
    (hprod : ∀ z, R.character z * R.character z⁻¹ = if z = 1 then (q : ℂ)^6 else 1) :
    ∃ η : Irr (normOne q), coefficient R η = (q : ℤ) * (q - 1) ∧
      ∀ ξ : Irr (normOne q), ξ ≠ η → coefficient R ξ = (q : ℤ) * (q - 1) + 1 := by
  apply ConductorWidth.unique_weil_small_multiplicity (coefficient R) (q : ℤ)
    (Int.natCast_nonneg q) _ _ (normOne_square_moment q R hprod)
  · have hc : Fintype.card (Irr (normOne q)) = q + 1 := by
      simpa only [Nat.card_eq_fintype_card] using central_irr_card q
    exact_mod_cast hc
  · rw [coefficient_sum, hdim]
    norm_cast

end Feit.ConductorWidthUnitaryCentralAny
