import Feit.ReducedOrbitImmersionStatementR8
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! PROPOSED OLD EXTERNAL INPUT — NOT APPROVED FOR USE.
This is the sole candidate registration target for the reduced-orbit theorem.
The algebraically closed base-field hypothesis is a literal antecedent of
its proposition, so source scope cannot disappear by section-parameter
elaboration or unfolding the geometry prototype. The earlier Statement
prototype remains preserved and unregistered. No inhabitant is supplied.
-/

noncomputable section
namespace Feit.ReducedOrbitImmersionInputR8
universe u
variable (k : Type u) [Field k]

/-- Exact narrow published scope: an algebraically closed base field and
all the actual scheme/action/stabilizer/quotient data of the prototype. -/
def Statement : Prop :=
  ∀ h : IsAlgClosed k,
    letI := h
    ReducedOrbitImmersionStatementR8.Statement k

end Feit.ReducedOrbitImmersionInputR8
