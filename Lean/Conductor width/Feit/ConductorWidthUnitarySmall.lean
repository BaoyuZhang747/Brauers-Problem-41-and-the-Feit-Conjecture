import Feit.ConductorWidthUnitaryCentral
import Feit.ConductorWidthWeilBalance

/-! The actual scalar-restriction moments select a unique multiplicity
q(q-1), with every other multiplicity one larger. All components occur.
This does not yet assert rationality or a normalized Weil trace. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]
local instance smallCentralIrrFinite : Fintype (Irr (normOne q)) := Fintype.ofFinite _

theorem scalarHom_injective : Function.Injective (scalarHom q) := by
  intro z w he
  apply Subtype.ext
  apply Units.ext
  have hv := congrArg (fun g : GU3 q => g.val.val 0 0) he
  exact hv

theorem scalarHom_range_central : (scalarHom q).range ≤ Subgroup.center (GU3 q) := by
  rintro g ⟨z, rfl⟩
  exact scalar_central q z

theorem centralMultiplicity_pattern (hq : Admissible q) :
    ∃ η : Irr (normOne q), centralMultiplicity q hq η = (q : ℤ) * (q - 1) ∧
      ∀ ξ : Irr (normOne q), ξ ≠ η → centralMultiplicity q hq ξ = (q : ℤ) * (q - 1) + 1 := by
  apply ConductorWidth.unique_weil_small_multiplicity (centralMultiplicity q hq) (q : ℤ)
    (Int.natCast_nonneg q) _ (centralMultiplicity_sum q hq) (centralMultiplicity_square_sum q hq)
  have hc : Fintype.card (Irr (normOne q)) = q + 1 := by
    simpa only [Nat.card_eq_fintype_card] using central_irr_card q
  exact_mod_cast hc

def smallCentralLabel (hq : Admissible q) : Irr (normOne q) :=
  (centralMultiplicity_pattern q hq).choose

theorem smallCentralLabel_multiplicity (hq : Admissible q) :
    centralMultiplicity q hq (smallCentralLabel q hq) = (q : ℤ) * (q - 1) :=
  (centralMultiplicity_pattern q hq).choose_spec.1

theorem otherCentralLabel_multiplicity (hq : Admissible q) (ξ : Irr (normOne q))
    (hξ : ξ ≠ smallCentralLabel q hq) :
    centralMultiplicity q hq ξ = (q : ℤ) * (q - 1) + 1 :=
  (centralMultiplicity_pattern q hq).choose_spec.2 ξ hξ

theorem centralMultiplicity_positive (hq : Admissible q) (ξ : Irr (normOne q)) :
    0 < centralMultiplicity q hq ξ := by
  have hq3 : (3 : ℤ) ≤ q := by exact_mod_cast admissible_ge_three hq
  by_cases hξ : ξ = smallCentralLabel q hq
  · rw [hξ, smallCentralLabel_multiplicity]
    nlinarith
  · rw [otherCentralLabel_multiplicity q hq ξ hξ]
    nlinarith

theorem smallCentralLabel_unique (hq : Admissible q) (ξ : Irr (normOne q)) :
    centralMultiplicity q hq ξ = (q : ℤ) * (q - 1) ↔ ξ = smallCentralLabel q hq := by
  constructor
  · intro hm
    by_contra hξ
    have ho := otherCentralLabel_multiplicity q hq ξ hξ
    omega
  · rintro rfl
    exact smallCentralLabel_multiplicity q hq

end Feit.ConductorWidthUnitary
