import Feit.FiniteCyclotomicFamily
import Feit.OrdinaryCharacterAction

/-! The coefficient choice needed by the original neutral CE application.
Apply the retained finite-family constructor to ALL ordinary characters of
the same finite group. This supplies one actual number field and literal
models, rather than deducing realization from character-value containment.
The actual CE block-sum identification remains a separate dictionary input.
No splitting theorem or lattice-independence argument is rebuilt. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralCoefficientModelsR57

/-- One actual coefficient field for all characters of the same finite group. -/
theorem exists_field_models {D : Type} [Group D] [Finite D]
    (hD : BrauerRealisationInput D) :
    ∃ Fbasis : IntermediateField ℚ ℂ, ∃ _ : NumberField Fbasis,
      ∀ psi : Irr D, ∃ d : ℕ,
        ∃ R : Representation Fbasis D (Fin d → Fbasis),
          ∀ n, (R.character n : ℂ) = psi n := by
  classical
  letI : Fintype (Irr D) := Fintype.ofFinite _
  let family := hD.finiteFamily (fun psi : Irr D => psi)
  refine ⟨family.field, inferInstance, ?_⟩
  intro psi
  exact ⟨psi.realization.degree, family.representation psi, family.affords psi⟩

end Feit.E6ZeroNeutralCoefficientModelsR57
