import Feit.LangInnerTwistSurjectivityR6
import Feit.WeightCentralizerSemilinearR6
import Feit.MatrixPermutationConjugationR3

/-! An actual internal block permutation is conjugation by its literal
permutation matrix. Therefore it does not alter Lang surjectivity of the
remaining coefficient/graph return map. The base Lang statement remains
explicit; in finite-field applications it must be supplied at the actual
cycle field, not silently at the original field. -/

noncomputable section
namespace Feit.WeightBlockHolonomyLangR6
open Matrix WeightCentralizerSemilinearR6 MatrixPermutationConjugationR3
open InnerTwistFixedCoordinatesR6 LangInnerTwistSurjectivityR6

variable (I A : Type*) [Fintype I] [DecidableEq I] [CommRing A]

theorem reindex_comp_eq_innerTwist (e : Equiv.Perm I)
    (F : MulAut (GeneralLinearGroup I A)) :
    reindex I A e * F=innerTwist F (permutationUnit A e) := by
  apply MulEquiv.ext
  intro g
  exact reindex_units_eq_conjugation A e (F g)

theorem reindex_comp_surjective (e : Equiv.Perm I)
    (F : MulAut (GeneralLinearGroup I A))
    (hLang : Function.Surjective (fun x : GeneralLinearGroup I A => x⁻¹*F x)) :
    Function.Surjective
      (fun x : GeneralLinearGroup I A => x⁻¹*(reindex I A e * F) x) := by
  rw [reindex_comp_eq_innerTwist]
  exact innerTwist_surjective F (permutationUnit A e) hLang

theorem reindex_comp_surjective_iff (e : Equiv.Perm I)
    (F : MulAut (GeneralLinearGroup I A)) :
    Function.Surjective
      (fun x : GeneralLinearGroup I A => x⁻¹*(reindex I A e * F) x) ↔
    Function.Surjective (fun x : GeneralLinearGroup I A => x⁻¹*F x) := by
  rw [reindex_comp_eq_innerTwist]
  exact innerTwist_surjective_iff F (permutationUnit A e)

theorem exists_reindex_solution (e : Equiv.Perm I)
    (F : MulAut (GeneralLinearGroup I A))
    (hLang : Function.Surjective (fun x : GeneralLinearGroup I A => x⁻¹*F x))
    (a : GeneralLinearGroup I A) :
    ∃ h y : GeneralLinearGroup I A,
      h⁻¹*F h=permutationUnit A e ∧ y⁻¹*F y=h*a*h⁻¹ ∧
      (h⁻¹*y*h)⁻¹*(reindex I A e * F) (h⁻¹*y*h)=a := by
  rw [reindex_comp_eq_innerTwist]
  exact exists_innerTwist_solution F (permutationUnit A e) hLang a

end Feit.WeightBlockHolonomyLangR6
