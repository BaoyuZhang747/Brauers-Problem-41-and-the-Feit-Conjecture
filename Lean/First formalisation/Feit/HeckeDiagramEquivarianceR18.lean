import Feit.HeckeDiagramAutomorphismR18
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Generator conjugation by one actual operator unit determines equivariance
of the full presented Hecke evaluator under the constructed diagram action. -/
noncomputable section
namespace Feit.HeckeDiagramEquivarianceR18
open CoxeterHeckePresentationR2 HeckeDiagramAutomorphismR18

variable (R : Type*) [CommRing R] {ι V : Type*}
  [AddCommGroup V] [Module R V]
  (M : CoxeterMatrix ι) (q : ι → R) (tau : Equiv.Perm ι)
  (hM : ∀ i j, M (tau i) (tau j) = M i j)
  (hq : ∀ i, q (tau i) = q i)

theorem evaluator_equivariant
    (E : CoxeterHeckePresentationR2.Algebra R M q →ₐ[R] Module.End R V)
    (Q : (Module.End R V)ˣ)
    (hQ : ∀ i, Q.val.comp ((E (generator R M q i)).comp Q.inv) =
      E (generator R M q (tau i)))
    (x : CoxeterHeckePresentationR2.Algebra R M q) :
    Q.val.comp ((E x).comp Q.inv) = E (automorphism R M q tau hM hq x) := by
  let Phi : Module.End R V →ₐ[R] Module.End R V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Q).conjAlgEquiv R).toAlgHom
  have heq : Phi.comp E = E.comp (automorphism R M q tau hM hq).toAlgHom := by
    apply CoxeterHeckePresentationR2.hom_ext R M q
    intro i
    change Phi (E (generator R M q i)) =
      E (automorphism R M q tau hM hq (generator R M q i))
    rw [automorphism_generator]
    exact hQ i
  exact congrArg
    (fun f : CoxeterHeckePresentationR2.Algebra R M q →ₐ[R] Module.End R V => f x) heq

theorem evaluate_equivariant (A : ι → Module.End R V)
    (hquad : ∀ i, (A i - algebraMap R (Module.End R V) (q i)) * (A i + 1) = 0)
    (hbraid : ∀ i j, word A (CoxeterSystem.braidWord M i j) =
      word A (CoxeterSystem.braidWord M j i))
    (Q : (Module.End R V)ˣ)
    (hQ : ∀ i, Q.val.comp ((A i).comp Q.inv) = A (tau i))
    (x : CoxeterHeckePresentationR2.Algebra R M q) :
    Q.val.comp ((evaluate R M q A hquad hbraid x).comp Q.inv) =
      evaluate R M q A hquad hbraid (automorphism R M q tau hM hq x) := by
  apply evaluator_equivariant R M q tau hM hq
    (evaluate R M q A hquad hbraid) Q ?_ x
  intro i
  simpa only [evaluate_generator] using hQ i

end Feit.HeckeDiagramEquivarianceR18
