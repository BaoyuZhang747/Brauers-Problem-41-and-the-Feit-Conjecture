import Feit.BKNTInductiveCondition
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Published inputs on actual alternating and projective linear groups

BKNT arXiv:2507.19618v1 Theorem 7.17 and Tapp arXiv:2507.21650v1
Theorem A assert the inductive Feit condition, including universal covers.
These inputs use the concrete semantic certificate from Definition 3.1.
They are not proved or instantiated here.

Family membership is witnessed by an actual group isomorphism to a group
constructed in Mathlib. No free family tag or arbitrary membership predicate
is used. No sporadic, Suzuki or Ree model is asserted by this file.
-/

noncomputable section
namespace Feit.BKNT

universe u

/-- An actual finite field, not merely its cardinality. -/
structure FiniteFieldModel where
  Carrier : Type u
  field : Field Carrier
  finite : Finite Carrier

attribute [instance] FiniteFieldModel.field FiniteFieldModel.finite

/-- The determinant-one matrix group modulo its actual center. -/
abbrev FiniteFieldModel.projectiveLinearTwo (K : FiniteFieldModel.{u}) :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) K.Carrier

/-- Concrete alternating-family membership, with the simplicity range. -/
def IsAlternatingModel (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ Nonempty (S.Carrier ≃* alternatingGroup (Fin n))

/-- Concrete PSL2-family membership over an actual finite field. -/
def IsProjectiveLinearTwoModel (S : NonabelianFiniteSimpleGroup.{u}) : Prop :=
  ∃ K : FiniteFieldModel.{u}, 4 ≤ Nat.card K.Carrier ∧
    Nonempty (S.Carrier ≃* K.projectiveLinearTwo)

/-- The exact published alternating-family input, retaining the actual
universal-cover semantic conclusion. BKNT Theorem 7.17 includes A6 and A7
through Lemma 5.2; no cover is replaced by the simple quotient. -/
def AlternatingInductiveInput : Prop :=
  ∀ S : NonabelianFiniteSimpleGroup.{u}, IsAlternatingModel S →
    HasInductiveFeitCertificate S

/-- The exact published PSL2-family input from Tapp Theorem A (v1).
This is for all simple PSL2 groups, including the exceptional q=9 cover.
The final journal theorem numbering remains a separate source-review question. -/
def ProjectiveLinearTwoInductiveInput : Prop :=
  ∀ S : NonabelianFiniteSimpleGroup.{u}, IsProjectiveLinearTwoModel S →
    HasInductiveFeitCertificate S

/-- Two external published results, on explicitly constructed group models.
No inhabitant is asserted. -/
structure KnownModelInductiveInputs : Prop where
  alternating : AlternatingInductiveInput.{u}
  projectiveLinearTwo : ProjectiveLinearTwoInductiveInput.{u}

theorem KnownModelInductiveInputs.certificate
    (h : KnownModelInductiveInputs.{u}) (S : NonabelianFiniteSimpleGroup.{u})
    (hS : IsAlternatingModel S ∨ IsProjectiveLinearTwoModel S) :
    HasInductiveFeitCertificate S := by
  rcases hS with hS | hS
  · exact h.alternating S hS
  · exact h.projectiveLinearTwo S hS

/-- Routing to the reviewed reduction input also needs the separately
declared published Definition-3.1-to-Theorem-4.3 implication. -/
theorem KnownModelInductiveInputs.theorem43
    (h : KnownModelInductiveInputs.{u}) (published : Theorem43FromInductiveInput.{u})
    (S : NonabelianFiniteSimpleGroup.{u})
    (hS : IsAlternatingModel S ∨ IsProjectiveLinearTwoModel S) :
    Theorem43Input S.Carrier :=
  published S (h.certificate S hS)

end Feit.BKNT
