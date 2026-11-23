import Feit.ConcreteSpecialLinearLangReducednessR8

/-! PROPOSED, UNAPPROVED finite-field source-domain wrapper.
This is the sole intended registration target. The earlier core definition
is not registered at its unrestricted base-field generality. No inhabitant
or consumer is provided.
-/

noncomputable section
namespace Feit.ConcreteSpecialLinearLangInputR8
variable (F K I : Type) [Field F] [Field K] [Fintype I] [DecidableEq I]

/-- CE7.2 over the actual algebraic closure of a finite field. All source
domain restrictions occur inside the transparent proposition. -/
def Statement : Prop :=
  ∀ (_hfinite : Finite F) (a : Algebra F K),
  letI := a
  Algebra.IsAlgebraic F K →
    ConcreteSpecialLinearLangReducednessR8.Statement K I

end Feit.ConcreteSpecialLinearLangInputR8
