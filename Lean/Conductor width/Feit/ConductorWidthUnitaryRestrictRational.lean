import Feit.ConductorWidthUnitaryRestrictUnique
import Feit.ConductorWidthWeilDescent

/-! # A uniquely sized actual SU3 Weil constituent is rational

Whole-Weil Galois invariance is proved on the actual original SU3 group.
The remaining hypotheses are literal occurrence and small-degree uniqueness,
to be supplied by the constituent/multiplicity calculation.
-/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil ConductorWidthUnitaryRestrictUnique

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

theorem unique_weil_constituent_rational (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hχ : characterInnerProduct χ.character
      (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0)
    (hu : ∀ ψ : OrdinaryIrreducibleCharacter (SU3 q), ψ.degree = χ.degree →
      characterInnerProduct ψ.character
        (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0 →
          ψ.character = χ.character) :
    (∀ s, ∃ r : ℚ, χ.character s = (r : ℂ)) ∧ χ.field = ⊥ := by
  let R := (unitaryLinearRepresentation q hq).comp (specialInclusion q)
  have hR : ∀ τ : ℂ ≃+* ℂ, ∀ s, τ (Representation.character R s) =
      Representation.character R s := fun τ s => unitaryLinear_character_fixed q hq τ s
  exact ⟨unique_degree_rational R χ hR hχ hu, unique_degree_field_eq_bot R χ hR hχ hu⟩

theorem small_weil_constituent_rational (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hd : χ.degree = q * (q - 1))
    (hχ : characterInnerProduct χ.character
      (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0)
    (hu : ∀ ψ : OrdinaryIrreducibleCharacter (SU3 q), ψ.degree = q * (q - 1) →
      characterInnerProduct ψ.character
        (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0 →
          ψ.character = χ.character) :
    (∀ s, ∃ r : ℚ, χ.character s = (r : ℂ)) ∧ χ.field = ⊥ :=
  unique_weil_constituent_rational q hq χ hχ (fun ψ hψ hocc => hu ψ (hψ.trans hd) hocc)

end Feit.ConductorWidthUnitary
