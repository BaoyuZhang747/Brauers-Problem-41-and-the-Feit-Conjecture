import Feit.MarkedLinearRadicalFixedSpacesR6
import Feit.MarkedUnitaryHyperbolicFormR6
import Feit.MatrixGraphFrobeniusR3

/-! The graph automorphism corrected by the literal reversal of the two
outside blocks preserves the ordered marked parabolic, Levi and radical. -/

noncomputable section
namespace Feit.MarkedLinearGraphAutomorphismR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearRadicalFixedSpacesR6 MarkedUnitaryHyperbolicFormR6
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3

variable (K : Type*) [Field K] (l v : ℕ)

def graph : MulAut (ambient K l v) := inverseTranspose.trans
  (Units.mapEquiv (Matrix.reindexRingEquiv K (reversal l v)).toMulEquiv)

theorem graph_entry (g : ambient K l v) (i j : Index l v) :
    (graph K l v g).val i j = g.inv ((reversal l v) j) ((reversal l v) i) := rfl

theorem graph_conjugation (g : ambient K l v) :
    graph K l v g = formUnit K l v * inverseTranspose g * (formUnit K l v)⁻¹ :=
  reindex_units_eq_conjugation K (reversal l v) (inverseTranspose g)

theorem graph_involutive : Function.Involutive (graph K l v) := by
  intro g
  apply Units.ext
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

theorem block_reversal (i : Index l v) : block l v ((reversal l v) i) = 2 - block l v i := by
  rcases i with i | (i | i) <;> rfl

theorem parabolic_preserved (g : ambient K l v) (hg : g ∈ parabolic K l v) :
    graph K l v g ∈ parabolic K l v := by
  intro i j hij
  change g.inv ((reversal l v) j) ((reversal l v) i) = 0
  apply (parabolic K l v).inv_mem hg
  rw [block_reversal, block_reversal]
  have hi := block_le_two l v i
  have hj := block_le_two l v j
  omega

theorem parabolic_mem_iff (g : ambient K l v) :
    graph K l v g ∈ parabolic K l v ↔ g ∈ parabolic K l v := by
  refine ⟨fun hg => ?_, parabolic_preserved K l v g⟩
  have h := parabolic_preserved K l v _ hg
  rw [graph_involutive K l v g] at h
  exact h

theorem levi_preserved (g : ambient K l v) (hg : g ∈ levi K l v) : graph K l v g ∈ levi K l v := by
  apply (mem_levi_iff K l v _).mpr
  intro i j hij
  rw [graph_entry]
  apply (mem_levi_iff K l v (g⁻¹)).mp ((levi K l v).inv_mem hg)
  rw [block_reversal, block_reversal]
  have hi := block_le_two l v i
  have hj := block_le_two l v j
  omega

theorem levi_mem_iff (g : ambient K l v) : graph K l v g ∈ levi K l v ↔ g ∈ levi K l v := by
  refine ⟨fun hg => ?_, levi_preserved K l v g⟩
  have h := levi_preserved K l v _ hg
  rw [graph_involutive K l v g] at h
  exact h

theorem radical_preserved (g : ambient K l v) (hg : g ∈ unipotentRadical K l v) :
    graph K l v g ∈ unipotentRadical K l v := by
  apply (mem_unipotentRadical_iff K l v _).mpr
  refine ⟨parabolic_preserved K l v g ((mem_unipotentRadical_iff K l v g).mp hg).1, ?_⟩
  ext i j
  by_cases hij : block l v i = block l v j
  · simp only [diagonalPart, hij, if_true]
    rw [graph_entry]
    have he := radical_entry K l v (g⁻¹) ((unipotentRadical K l v).inv_mem hg)
      ((reversal l v) j) ((reversal l v) i) (by rw [block_reversal, block_reversal, hij])
    exact he.trans (by simp [Matrix.one_apply, (reversal l v).injective.eq_iff, eq_comm])
  · have hne : i ≠ j := fun h => hij (congrArg (block l v) h)
    simp [diagonalPart, hij, Matrix.one_apply, hne]

theorem radical_mem_iff (g : ambient K l v) :
    graph K l v g ∈ unipotentRadical K l v ↔ g ∈ unipotentRadical K l v := by
  refine ⟨fun hg => ?_, radical_preserved K l v g⟩
  have h := radical_preserved K l v _ hg
  rw [graph_involutive K l v g] at h
  exact h

theorem graph_det (g : ambient K l v) : (graph K l v g).val.det = g.inv.det := by
  change (Matrix.reindex (reversal l v) (reversal l v) g.inv.transpose).det = _
  rw [Matrix.det_reindex_self, Matrix.det_transpose]

theorem determinant_one_iff (g : ambient K l v) :
    (graph K l v g).val.det = 1 ↔ g.val.det = 1 := by
  rw [graph_det]
  have hm : g.val.det * g.inv.det = 1 := by rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  constructor <;> intro hd <;> simpa only [hd, mul_one, one_mul] using hm

theorem specialParabolic_mem_iff (g : ambient K l v) :
    (graph K l v g ∈ parabolic K l v ∧ (graph K l v g).val.det = 1) ↔
      (g ∈ parabolic K l v ∧ g.val.det = 1) := by
  rw [parabolic_mem_iff, determinant_one_iff]

theorem specialLevi_mem_iff (g : ambient K l v) :
    (graph K l v g ∈ levi K l v ∧ (graph K l v g).val.det = 1) ↔
      (g ∈ levi K l v ∧ g.val.det = 1) := by
  rw [levi_mem_iff, determinant_one_iff]

end Feit.MarkedLinearGraphAutomorphismR6
