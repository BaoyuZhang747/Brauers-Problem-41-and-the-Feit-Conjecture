import Feit.PermutationDiagonalNormR7
import Feit.ProjectiveDiagonalCentralizerR6
import Feit.StandardMatrixFixedDeterminantR6
import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.ScalarTorusNormR3

/-! A genuine fixed determinant lift inside the SAME equality-weight
centralizer. A scalar norm is placed on the actual permutation orbit of a
diagonal coordinate; the existing scalar norm theorem supplies the lift.
Both coefficient and inverse-coefficient cases include characteristic two. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.WeightCentralizerFixedDeterminantR7
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearCentralizerDeterminantR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerSemilinearR6
open MatrixGraphFrobeniusR3 StandardMatrixFixedDeterminantR6
open PermutationDiagonalNormR7 FiniteTorusNormR3 FiniteTorusCharacterFourierR3

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (L : Type*) [Field L]

def diagonal (d : I → Lˣ) : centralizer I w L :=
  ⟨ProjectiveDiagonalCentralizerR6.diagonalUnit L I d,by
    apply (mem_centralizer I w L _).mpr
    intro i j hij
    have hne : i≠j := fun h => hij (congrArg w h)
    exact Matrix.diagonal_apply_ne _ hne⟩

theorem diagonal_det (d : I → Lˣ) :
    determinant I w L (diagonal I w L d)=total I Lˣ d := by
  apply Units.ext
  change (Matrix.diagonal (fun i => (d i:L))).det=↑(∏ i,d i)
  rw [Matrix.det_diagonal]
  simp only [Units.coe_prod]

def scalarAction (graph : Bool) (f : L ≃+* L) : MulAut Lˣ :=
  if graph then scalarInverseCoefficients L f else scalarCoefficients L f

theorem reindex_det (e : Equiv.Perm I) (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (reindex I L e g)=GeneralLinearGroup.det g := by
  apply Units.ext
  exact Matrix.det_reindex_self e g.val

theorem determinant_action (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (g : centralizer I w L) :
    determinant I w L (action I L w e he graph f g)=
      scalarAction L graph f (determinant I w L g) := by
  cases graph
  · change GeneralLinearGroup.det (reindex I L e (coefficients f g.val))=_
    rw [reindex_det,coefficients_det]
    rfl
  · change GeneralLinearGroup.det (reindex I L e (inverseTranspose (coefficients f g.val)))=_
    rw [reindex_det,inverseTranspose_det,coefficients_det]
    rfl

theorem diagonal_action (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (d : I → Lˣ) :
    action I L w e he graph f (diagonal I w L d)=
      diagonal I w L (tupleAction I Lˣ e (scalarAction L graph f) d) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  cases graph
  · change f (Matrix.diagonal (fun k => (d k:L)) (e.symm i) (e.symm j))=
      Matrix.diagonal (fun k => (scalarCoefficients L f (d (e.symm k)):L)) i j
    by_cases hij : i=j
    · subst j; simp [scalarCoefficients]
    · have hne : e.symm i≠e.symm j := fun h => hij (e.symm.injective h)
      simp [Matrix.diagonal_apply,hij,hne]
  · change f (Matrix.diagonal (fun k => (↑((d k)⁻¹):L)) (e.symm j) (e.symm i))=
      Matrix.diagonal (fun k => (scalarInverseCoefficients L f (d (e.symm k)):L)) i j
    by_cases hij : i=j
    · subst j; simp [scalarInverseCoefficients,scalarCoefficients]
    · have hne : e.symm j≠e.symm i := fun h => hij (e.symm.injective h).symm
      simp [Matrix.diagonal_apply,hij,hne]

theorem fixed_determinant_of_norm (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (graph : Bool) (f : L ≃+* L) (i₀ : I)
    (hNorm : Function.Surjective (norm (scalarAction L graph f) 1 (orderOf e)))
    (b : Lˣ) (hb : scalarAction L graph f b=b) :
    ∃ g : centralizer I w L,action I L w e he graph f g=g ∧ determinant I w L g=b := by
  obtain ⟨d,hd,hdet⟩ := exists_fixed_total I Lˣ e (scalarAction L graph f)
    (orderOf e) (pow_orderOf_eq_one e) i₀ hNorm b hb
  refine ⟨diagonal I w L d,?_,(diagonal_det I w L d).trans hdet⟩
  rw [diagonal_action,hd]

end Feit.WeightCentralizerFixedDeterminantR7

namespace Feit.WeightCentralizerFixedDeterminantR7
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearCentralizerDeterminantR6
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (e : Equiv.Perm I) (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j) (i₀ : I)

include i₀

theorem linear_fixed_determinant (b : Lˣ)
    (hb : scalarAction L false (qFrobeniusEquiv F L) b=b) :
    ∃ g : centralizer I w L,action I L w e he false (qFrobeniusEquiv F L) g=g ∧
      determinant I w L g=b :=
  fixed_determinant_of_norm I w L e he false (qFrobeniusEquiv F L) i₀
    (ScalarTorusNormR3.linear_norm_surjective F L 1 (orderOf e) (orderOf_pos e)) b hb

theorem graph_fixed_determinant (b : Lˣ)
    (hb : scalarAction L true (qFrobeniusEquiv F L) b=b) :
    ∃ g : centralizer I w L,action I L w e he true (qFrobeniusEquiv F L) g=g ∧
      determinant I w L g=b :=
  fixed_determinant_of_norm I w L e he true (qFrobeniusEquiv F L) i₀
    (ScalarTorusNormR3.unitary_norm_surjective F L 1 (orderOf e) (orderOf_pos e)) b hb

end Feit.WeightCentralizerFixedDeterminantR7
