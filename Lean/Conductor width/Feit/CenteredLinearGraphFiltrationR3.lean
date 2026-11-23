import Feit.CenteredLinearGraphDatumR3
import Feit.WeightedUnipotentSubgroupsR2

/-! Inverse transpose followed by the actual signed reversal preserves
each positive weighted unipotent subgroup. The argument uses literal
matrix support, including inverse closure of the weighted subgroup. -/

noncomputable section
namespace Feit.CenteredLinearGraphFiltrationR3
open CenteredJordanSumR2 CenteredStringHermitianR2 WeightedReversalHermitianR2
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open CenteredGraphConjugacyR3 GradedMatrixDatumActionR3
open CenteredUnitaryDatumCorrectionR3

variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ)

def graphAutomorphism : (Matrix (Index lengths) (Index lengths) K)ˣ ≃*
    (Matrix (Index lengths) (Index lengths) K)ˣ :=
  MatrixGraphFrobeniusR3.inverseTranspose.trans (MulAut.conj (graphUnit lengths))

theorem graphAutomorphism_apply (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    graphAutomorphism K lengths u = graphUnit lengths *
      MatrixGraphFrobeniusR3.inverseTranspose u * (graphUnit lengths)⁻¹ := by
  simp [graphAutomorphism]

theorem graph_adjoint_mem_filtration_iff (a : ℤ)
    (X : Matrix (Index lengths) (Index lengths) K) :
    adjoint (AlgEquiv.refl : K ≃ₐ[K] K) (reversal lengths) (signs lengths) X ∈
        filtration K (weights lengths) a ↔ X ∈ filtration K (weights lengths) a := by
  constructor
  · intro h i j hij
    have hab : weights lengths (reversal lengths j) - weights lengths (reversal lengths i) < a := by
      simpa only [weights_reversal, neg_sub_neg] using hij
    have he := h (reversal lengths j) (reversal lengths i) hab
    rw [adjoint_apply _ _ _ (reversal_involutive lengths)] at he
    rw [reversal_involutive lengths i, reversal_involutive lengths j] at he
    simpa only [AlgEquiv.coe_refl, id_eq, mul_eq_zero,
      inv_eq_zero, signs_ne_zero, false_or, or_false] using he
  · intro h i j hij
    rw [adjoint_apply _ _ _ (reversal_involutive lengths)]
    have hab : weights lengths (reversal lengths j) - weights lengths (reversal lengths i) < a := by
      simpa only [weights_reversal, neg_sub_neg] using hij
    rw [h _ _ hab, map_zero, mul_zero, zero_mul]

theorem graphAutomorphism_sub_one (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    (graphAutomorphism K lengths u).val - 1 =
      adjoint (AlgEquiv.refl : K ≃ₐ[K] K) (reversal lengths) (signs lengths) (u.inv - 1) := by
  rw [graphAutomorphism_apply]
  change (graphUnit (K := K) lengths).val * u.inv.transpose *
      (graphUnit (K := K) lengths).inv - 1 = _
  simp only [adjoint, AlgEquiv.coe_refl, Matrix.map_id, Matrix.transpose_sub,
    Matrix.transpose_one, mul_sub, sub_mul, mul_one]
  change _ = (graphUnit (K := K) lengths).val * u.inv.transpose *
    (graphUnit (K := K) lengths).inv -
      (graphUnit (K := K) lengths).val * (graphUnit (K := K) lengths).inv
  rw [(graphUnit (K := K) lengths).val_inv]

theorem graphAutomorphism_mem_iff (a : ℤ) (ha : 0 < a)
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    graphAutomorphism K lengths u ∈ unitSubgroup K (weights lengths) a ha ↔
      u ∈ unitSubgroup K (weights lengths) a ha := by
  rw [mem_unitSubgroup, graphAutomorphism_sub_one, graph_adjoint_mem_filtration_iff]
  change u⁻¹ ∈ unitSubgroup K (weights lengths) a ha ↔ u ∈ unitSubgroup K (weights lengths) a ha
  exact ⟨fun h => by simpa only [inv_inv] using (unitSubgroup K (weights lengths) a ha).inv_mem h,
    fun h => (unitSubgroup K (weights lengths) a ha).inv_mem h⟩

/-- The literal restriction of the ambient graph automorphism, with its
inverse inherited from the actual ambient equivalence. -/
def graphFiltrationEquiv (a : ℤ) (ha : 0 < a) :
    unitSubgroup K (weights lengths) a ha ≃* unitSubgroup K (weights lengths) a ha where
  toFun u := ⟨graphAutomorphism K lengths u.val,
    (graphAutomorphism_mem_iff K lengths a ha u.val).mpr u.property⟩
  invFun u := ⟨(graphAutomorphism K lengths).symm u.val, by
    exact (graphAutomorphism_mem_iff K lengths a ha _).mp
      (by simp only [MulEquiv.apply_symm_apply]; exact u.property)⟩
  left_inv u := by apply Subtype.ext; exact (graphAutomorphism K lengths).symm_apply_apply u.val
  right_inv u := by apply Subtype.ext; exact (graphAutomorphism K lengths).apply_symm_apply u.val
  map_mul' u v := by apply Subtype.ext; exact map_mul (graphAutomorphism K lengths) u.val v.val

@[simp] theorem graphFiltrationEquiv_val (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths) a ha) :
    (graphFiltrationEquiv K lengths a ha u).val = graphAutomorphism K lengths u.val := rfl

/-- Actual stabilizers of the integer grading preserve the full support
filtration by multiplication with their degree-zero matrices and inverses. -/
theorem stabilizer_conjugation_mem_filtration (a : ℤ)
    (s : MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths))
    (X : Matrix (Index lengths) (Index lengths) K)
    (hX : X ∈ filtration K (weights lengths) a) :
    s.val.val * X * s.val.inv ∈ filtration K (weights lengths) a := by
  have hs := (mem_stabilizer_datum_iff K (Index lengths) (weights lengths)
    (shiftOperator lengths K) s.val).mp s.property
  have hi := (mem_stabilizer_datum_iff K (Index lengths) (weights lengths)
    (shiftOperator lengths K) s.val⁻¹).mp (Subgroup.inv_mem _ s.property)
  have hs0 := grade_le_filtration (weights lengths) 0 0 le_rfl hs.1
  have hi0 := grade_le_filtration (weights lengths) 0 0 le_rfl hi.1
  have hx := mul_mem_filtration (weights lengths) 0 a s.val.val X hs0 hX
  have hz := mul_mem_filtration (weights lengths) (0 + a) 0 (s.val.val * X) s.val.inv hx hi0
  simpa only [zero_add, add_zero] using hz

theorem stabilizer_conjugation_mem (a : ℤ) (ha : 0 < a)
    (s : MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths))
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ)
    (hu : u ∈ unitSubgroup K (weights lengths) a ha) :
    s.val * u * s.val⁻¹ ∈ unitSubgroup K (weights lengths) a ha := by
  rw [mem_unitSubgroup]
  have h := stabilizer_conjugation_mem_filtration K lengths a s (u.val - 1) hu
  have he : s.val.val * (u.val - 1) * s.val.inv =
      (s.val * u * s.val⁻¹).val - 1 := by
    change s.val.val * (u.val - 1) * s.val.inv = s.val.val * u.val * s.val.inv - 1
    simp only [mul_sub, sub_mul, mul_one, s.val.val_inv]
  rwa [he] at h

end Feit.CenteredLinearGraphFiltrationR3
