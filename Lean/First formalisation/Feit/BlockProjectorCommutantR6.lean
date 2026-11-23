import Feit.GeneralLinearWeightCentralizerR6

/-! A nontrivial equality-weight block projector detects properness on
actual represented groups. Scalar matrix commutant is an explicit property
to be proved for the original SL/SU representation. No density of finite
rational points, algebraic properness implication or classification is used. -/

noncomputable section
open scoped Classical
namespace Feit.BlockProjectorCommutantR6
open Matrix

variable (I : Type*) [Fintype I] [DecidableEq I]
  (L : Type*) [Field L] (w : I → ℤ)

def projector (i : I) : Matrix I I L :=
  Matrix.diagonal (fun j => if w j = w i then 1 else 0)

theorem projector_commutes (i : I) (g : GeneralLinearGroup I L)
    (hg : g ∈ GeneralLinearWeightCentralizerR6.centralizer I w L) :
    projector I L w i * g.val = g.val * projector I L w i := by
  ext j k
  simp only [projector, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : w j = w i <;> by_cases hk : w k = w i
  · simp [hj,hk]
  · have hjk : w j ≠ w k := fun he => hk (he.symm.trans hj)
    rw [(GeneralLinearWeightCentralizerR6.mem_centralizer I w L g).mp hg j k hjk]
    simp
  · have hjk : w j ≠ w k := fun he => hj (he.trans hk)
    rw [(GeneralLinearWeightCentralizerR6.mem_centralizer I w L g).mp hg j k hjk]
    simp
  · simp [hj,hk]

theorem projector_not_scalar (i j : I) (hij : w i ≠ w j) (c : L) :
    projector I L w i ≠ Matrix.scalar I c := by
  intro he
  have hi := congrArg (fun A : Matrix I I L => A i i) he
  have hj := congrArg (fun A : Matrix I I L => A j j) he
  simp only [projector, Matrix.diagonal_apply_eq, if_pos rfl,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hi
  simp only [projector, Matrix.diagonal_apply_eq, if_neg hij.symm,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hj
  exact one_ne_zero (hi.trans hj.symm)

theorem centralizer_preimage_proper {G : Type*} [Group G]
    (r : G →* GeneralLinearGroup I L)
    (hcommutant : ∀ A : Matrix I I L,
      (∀ g : G, A * (r g).val = (r g).val * A) →
        ∃ c : L, A = Matrix.scalar I c)
    (i j : I) (hij : w i ≠ w j) :
    (GeneralLinearWeightCentralizerR6.centralizer I w L).comap r < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  obtain ⟨c,hc⟩ := hcommutant (projector I L w i) (by
    intro g
    apply projector_commutes I L w i (r g)
    change g ∈ (GeneralLinearWeightCentralizerR6.centralizer I w L).comap r
    rw [he]
    trivial)
  exact projector_not_scalar I L w i j hij c hc

end Feit.BlockProjectorCommutantR6
