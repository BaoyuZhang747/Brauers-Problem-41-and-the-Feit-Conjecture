import Feit.WeightCentralizerFixedDeterminantR7

/-! Fixed determinant matching inside the actual equality-weight centralizer.
The lift comes from the existing scalar norm construction, with the same
coefficient or inverse-coefficient Frobenius and actual permutation. -/
noncomputable section
open scoped Classical
namespace Feit.WeightCentralizerRegularSupplementR7
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearCentralizerDeterminantR6
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerSemilinearR6
open WeightCentralizerFixedDeterminantR7 StandardMatrixFixedDeterminantR6
open MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem ambient_det (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (ambient I L e b f g)=
      scalarAction L b f (GeneralLinearGroup.det g) := by
  cases b
  · change GeneralLinearGroup.det (reindex I L e (coefficients f g))=_
    rw [reindex_det,coefficients_det]
    rfl
  · change GeneralLinearGroup.det (reindex I L e (inverseTranspose (coefficients f g)))=_
    rw [reindex_det,inverseTranspose_det,coefficients_det]
    rfl

variable (F : Type*) [Field F] [Finite F] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (w : I → ℤ) (e : Equiv.Perm I)
  (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) (i₀ : I)

include he i₀

theorem fixed_matching_det (b : Bool) (g : GeneralLinearGroup I L)
    (hg : ambient I L e b (qFrobeniusEquiv F L) g=g) :
    ∃ c : centralizer I w L,
      ambient I L e b (qFrobeniusEquiv F L) c.val=c.val ∧
        GeneralLinearGroup.det c.val=GeneralLinearGroup.det g := by
  have hb : scalarAction L b (qFrobeniusEquiv F L) (GeneralLinearGroup.det g)=
      GeneralLinearGroup.det g :=
    (ambient_det I L e b (qFrobeniusEquiv F L) g).symm.trans
      (congrArg GeneralLinearGroup.det hg)
  cases b
  · obtain ⟨c,hc,hd⟩ := linear_fixed_determinant F L I w e he i₀ _ hb
    exact ⟨c,congrArg Subtype.val hc,hd⟩
  · obtain ⟨c,hc,hd⟩ := graph_fixed_determinant F L I w e he i₀ _ hb
    exact ⟨c,congrArg Subtype.val hc,hd⟩

end Feit.WeightCentralizerRegularSupplementR7
