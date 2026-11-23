import Feit.UniverseCharacterSumR31
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! The precise canonical character/component source boundary.
Serre, Linear Representations of Finite Groups, Theorems 4 and 8, identifies
occurrence with the nonzero canonical component. Equality with the native
sSup component is the stated standard consequence, not a printed Lean type.
This is a proposition definition only; no inhabitant or axiom is supplied. -/
noncomputable section
namespace Feit.CanonicalCharacterIsotypicInputR31

universe u v

/-- Universal finite-group complex correspondence, retaining the same actual
realization and allowing the zero representation. No upper action is present. -/
def Input : Prop :=
  ∀ (G : Type u) [Group G] [Finite G]
    (V : Type v) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V),
    ∃ e : {chi : Irr G // characterInnerProduct rho.character (chi : G → ℂ) ≠ 0} ≃
        isotypicComponents (MonoidAlgebra ℂ G) rho.asModule,
      ∀ chi, (e chi).val =
        isotypicComponent (MonoidAlgebra ℂ G) rho.asModule
          chi.val.realization.representation.asModule

end Feit.CanonicalCharacterIsotypicInputR31
