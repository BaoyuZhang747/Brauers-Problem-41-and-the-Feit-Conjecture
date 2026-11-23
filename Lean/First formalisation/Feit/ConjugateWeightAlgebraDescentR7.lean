import Feit.ConjugateWeightRationalAlgebraR7
import Feit.AlgebraicClosureMatrixSubspaceDescentStatementR7
import Feit.MatrixSubalgebraScalarExtensionR7

/-! The registered exact old semilinear matrix-subspace statement yields
scalar descent of the ACTUAL same-h block algebra. The rational algebra and
its faithful tensor embedding are independently constructed; no descended
model, algebra isomorphism or subgroup identification is an input. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightAlgebraDescentR7
open Matrix ConjugateWeightMatrixAlgebraR7 ConjugateWeightRationalAlgebraR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open AlgebraicClosureMatrixSubspaceDescentStatementR7

variable (F L I : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h = h * permutationUnit L e)
  (hDescent : Statement F L I)

include he hh hDescent in
theorem span_rational :
    Submodule.span L (Set.range (fun b : rationalAlgebra L I w h F =>
      b.val.map (algebraMap F L))) = (conjugateAlgebra L I w h).toSubmodule := by
  have hs := hDescent (conjugateAlgebra L I w h).toSubmodule (fun A => by
    change A.map (fun x => x^Nat.card F) ∈ conjugateAlgebra L I w h ↔
      A ∈ conjugateAlgebra L I w h
    have hf : A.map (fun x => x^Nat.card F) = A.map (qFrobeniusEquiv F L) := by
      ext i j
      exact (qFrobeniusEquiv_apply F L (A i j)).symm
    rw [hf]
    exact coefficients_mem_iff L I w h (qFrobeniusEquiv F L) e he hh A)
  have hr : rationalMatrices F L I (conjugateAlgebra L I w h).toSubmodule =
      Set.range (fun b : rationalAlgebra L I w h F => b.val.map (algebraMap F L)) := by
    ext A
    change (A ∈ conjugateAlgebra L I w h ∧ ∃ B : Matrix I I F,
      A=B.map (algebraMap F L)) ↔ ∃ b : rationalAlgebra L I w h F,
        b.val.map (algebraMap F L)=A
    simpa only [eq_comm] using rational_image L I w h F A
  rw [hr] at hs
  exact hs

include he hh hDescent in
theorem range_eq :
    LinearMap.range (MatrixSubalgebraScalarExtensionR7.baseChange F L I
      (rationalAlgebra L I w h F)).toLinearMap = (conjugateAlgebra L I w h).toSubmodule := by
  rw [MatrixSubalgebraScalarExtensionR7.range_eq_span, span_rational F L I w h e he hh hDescent]

def descendedMap : L ⊗[F] rationalAlgebra L I w h F →ₐ[L] conjugateAlgebra L I w h :=
  (MatrixSubalgebraScalarExtensionR7.baseChange F L I (rationalAlgebra L I w h F)).codRestrict
    (conjugateAlgebra L I w h) (fun x => by
      change MatrixSubalgebraScalarExtensionR7.baseChange F L I
        (rationalAlgebra L I w h F) x ∈ (conjugateAlgebra L I w h).toSubmodule
      rw [← range_eq F L I w h e he hh hDescent]
      exact ⟨x,rfl⟩)

theorem descendedMap_injective : Function.Injective (descendedMap F L I w h e he hh hDescent) := by
  intro x y hxy
  apply MatrixSubalgebraScalarExtensionR7.baseChange_injective F L I (rationalAlgebra L I w h F)
  exact congrArg Subtype.val hxy

theorem descendedMap_surjective : Function.Surjective (descendedMap F L I w h e he hh hDescent) := by
  intro x
  have hx : x.val ∈ LinearMap.range (MatrixSubalgebraScalarExtensionR7.baseChange F L I
      (rationalAlgebra L I w h F)).toLinearMap := by
    rw [range_eq F L I w h e he hh hDescent]
    exact x.property
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,Subtype.ext ha⟩

def descendedEquiv : L ⊗[F] rationalAlgebra L I w h F ≃ₐ[L] conjugateAlgebra L I w h :=
  AlgEquiv.ofBijective (descendedMap F L I w h e he hh hDescent)
    ⟨descendedMap_injective F L I w h e he hh hDescent,
      descendedMap_surjective F L I w h e he hh hDescent⟩

theorem descendedEquiv_tmul (a : L) (b : rationalAlgebra L I w h F) :
    (descendedEquiv F L I w h e he hh hDescent (a ⊗ₜ[F] b)).val =
      a • b.val.map (algebraMap F L) := rfl

end Feit.ConjugateWeightAlgebraDescentR7
