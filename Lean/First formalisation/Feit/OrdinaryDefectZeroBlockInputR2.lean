import Feit.FixedGlobalOrdinaryBlockSupportR2
import Feit.ActualBrauerProjectionR2
import Feit.NavarroSpathLinearRelativeDefectInputR2

/-! The general degree-defect-zero block theorem, with an actual coefficient
model. Navarro (1998), Theorem 3.18(d) => (c), printed pages 61--62, supplies
the defect-zero conclusion. Ordinary membership is interpreted by the same
fixed-convention reduction characterization in Theorems 3.3 and 3.11.

This is a transparent universal published input, without an inhabitant. The
actual F-realization is essential: an arbitrary number field need not realize
an arbitrary ordinary character. No source group or source conclusion occurs.
-/

noncomputable section
namespace Feit.GlobalBrauerResidueConvention

open ModularBlocks ActualBrauerProjectionR2 NavarroSpathLinearRelativeDefectInputR2

variable {p : ℕ} [Fact p.Prime] (C : GlobalBrauerResidueConvention p)

/-- The published general theorem in actual fixed-C reduction coordinates.
The coefficient model is supplied; the genuine block and its trivial defect
are conclusions. No block support or defect outcome is an antecedent. -/
def DefectZeroBlockInput : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F]
    (G : Type) [Group G] [Finite G] (χ : Irr G)
    (d : ℕ) (ρ : Representation F G (Fin d → F)),
    (∀ g, (ρ.character g : ℂ) = χ g) → DefectZero p χ →
      ∃ b : Block C.field G,
        ModelSupported C F b ρ ∧ IsDefectGroupByProjection p b ⊥

/-- The same actual model witnesses the ordinary support predicate. -/
theorem exists_trivial_defect_block (h : C.DefectZeroBlockInput)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    {G : Type} [Group G] [Finite G] (χ : Irr G)
    {d : ℕ} (ρ : Representation F G (Fin d → F))
    (hρ : ∀ g, (ρ.character g : ℂ) = χ g) (hχ : DefectZero p χ) :
    ∃ b : Block C.field G,
      OrdinarySupportedAt C F b χ ∧ IsDefectGroupByProjection p b ⊥ := by
  obtain ⟨b, hb, hd⟩ := h F G χ d ρ hρ hχ
  exact ⟨b, ⟨d, ρ, hρ, hb⟩, hd⟩

end Feit.GlobalBrauerResidueConvention
