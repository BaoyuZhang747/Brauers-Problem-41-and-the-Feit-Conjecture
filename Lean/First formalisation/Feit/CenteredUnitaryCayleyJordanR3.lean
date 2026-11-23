import Feit.CayleyPowerKernelsR3
import Feit.CenteredGraphConjugacyR3
import Feit.MatrixSimilarityKernelsR3

/-! The explicit positive-grade signed-skew matrix -D^t has an actual
Jordan-string basis. Its genuine rational inverse Cayley unit has exactly
the same power-kernel profile. No orbit-density, weighted-Dynkin association
or GGGR identification is asserted. -/

noncomputable section
namespace Feit.CenteredUnitaryCayleyJordanR3
open CenteredJordanSumR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open CenteredUnitaryFiltrationR2 CenteredGraphConjugacyR3
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2
open WeightedReversalHermitianR2 SignedHermitianStringCoefficientsR2
open MatrixSimilarityKernelsR3 ActualJordanModelUniquenessR3

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K] (lengths : S → ℕ)

/-- The graph-opposite positive-grade nilpotent, with the sign explicit. -/
def positiveElement : SourceMatrix K lengths := -(shiftOperator lengths K).transpose

omit [Fintype S] in
theorem positiveElement_grade : positiveElement (K := K) lengths ∈ grade K (weights lengths) 2 := by
  apply Submodule.neg_mem
  simpa only [neg_neg] using transpose_mem_grade (weights lengths) (-2)
    (shiftOperator lengths K) (shiftOperator_mem_grade lengths K)

theorem positiveElement_filtered : positiveElement (K := K) lengths ∈ filtration K (weights lengths) 2 :=
  grade_le_filtration (weights lengths) 2 2 le_rfl (positiveElement_grade lengths)

theorem positiveElement_nilpotent : IsNilpotent (positiveElement (K := K) lengths) :=
  isNilpotent_of_positive_filtration (weights lengths) 2 (by decide) _
    (positiveElement_filtered lengths)

/-- The signed reversal gives a literal Jordan-string model for this matrix. -/
theorem positiveElement_stringModel :
    HasStringModel K (positiveElement (K := K) lengths).mulVecLin lengths := by
  let g := graphUnit (K := K) lengths
  have he : g.val * positiveElement lengths = shiftOperator lengths K * g.val := by
    have h := congrArg (fun A : SourceMatrix K lengths => A * g.val)
      (graph_conjugates_shift (K := K) lengths)
    change (g.val * positiveElement lengths * g.inv) * g.val = _ at h
    simpa only [mul_assoc, g.inv_val, mul_one] using h
  exact ⟨unitLinearEquiv g, unit_intertwines g _ _ he⟩

theorem positiveElement_power_ker_finrank (k : ℕ) :
    Module.finrank K (LinearMap.ker (positiveElement (K := K) lengths ^ k).mulVecLin) =
      ∑ s, min (lengths s) k := by
  rw [mulVecLin_pow]
  exact model_power_kernel_dimension K _ lengths (positiveElement_stringModel lengths) k

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

private theorem string_transpose_shift_skew (d : ℕ) :
    stringAdjoint F K hquad d (JordanStringMatricesR2.shift K d).transpose =
      -(JordanStringMatricesR2.shift K d).transpose := by
  ext i j
  rw [stringAdjoint_apply]
  by_cases hij : j.val = i.val + 1
  · have hrev : i.rev.val = j.rev.val + 1 := by simp only [Fin.val_rev]; omega
    simp only [Matrix.transpose_apply, JordanStringMatricesR2.shift,
      JordanStringMatricesR2.translation, if_pos hrev, map_one, mul_one,
      Matrix.neg_apply, if_pos hij]
    rw [entryCoefficient_next F K hquad d j.rev i.rev hrev]
    simp only [inv_neg, neg_mul, inv_mul_cancel₀ (entryCoefficient_ne_zero F K hquad d j.rev)]
  · have hrev : i.rev.val ≠ j.rev.val + 1 := by simp only [Fin.val_rev]; omega
    simp only [Matrix.transpose_apply, JordanStringMatricesR2.shift,
      JordanStringMatricesR2.translation, if_neg hij, if_neg hrev, map_zero,
      mul_zero, zero_mul, Matrix.neg_apply, neg_zero]

theorem source_transpose_shift_skew :
    sourceAdjoint F K hquad lengths (shiftOperator lengths K).transpose =
      -(shiftOperator lengths K).transpose := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hst : s = t
  · subst t
    simp only [reversal_apply, coefficients, Matrix.transpose_apply,
      shiftOperator, Matrix.blockDiagonal'_apply_eq, Matrix.neg_apply]
    exact (stringAdjoint_apply F K hquad (lengths s)
      (JordanStringMatricesR2.shift K (lengths s)).transpose i j).symm.trans
        (congrArg (fun X => X i j) (string_transpose_shift_skew F K hquad (lengths s)))
  · simp only [reversal_apply, Matrix.transpose_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        i.rev j.rev hst,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift K (lengths s))
        j i (Ne.symm hst), Matrix.neg_apply, map_zero, mul_zero, zero_mul, neg_zero]

theorem positiveElement_skew : IsHSkew F K hquad lengths (positiveElement (K := K) lengths) := by
  change sourceAdjoint F K hquad lengths (-(shiftOperator lengths K).transpose) = _
  rw [sourceAdjoint_formula, Matrix.map_neg _ (map_neg _), Matrix.transpose_neg,
    mul_neg, neg_mul, ← sourceAdjoint_formula, source_transpose_shift_skew]
  rfl

/-- The actual rational U2 element obtained from the constructed trace-one
Cayley map and the explicit positive-grade matrix. -/
def unipotent : unitaryFiltration F K hquad lengths 2 (by decide) :=
  uncayleyUnitInFiltration F K hquad lengths 2 (by decide)
    (positiveElement lengths) (positiveElement_filtered lengths)
    (positiveElement_skew lengths F K hquad)

theorem unipotent_val : (unipotent lengths F K hquad).val.val =
    sourceUncayley F K hquad lengths (positiveElement lengths) :=
  uncayleyUnitInFiltration_val _ _ _ _ _ _ _ _ _

theorem unipotent_power_ker_eq (k : ℕ) :
    LinearMap.ker (((unipotent lengths F K hquad).val.val - 1) ^ k).mulVecLin =
      LinearMap.ker (positiveElement (K := K) lengths ^ k).mulVecLin :=
  CayleyPowerKernelsR3.filtered_power_ker_eq _ _ _ _ _ _ _ _ _ _

theorem unipotent_power_ker_finrank (k : ℕ) :
    Module.finrank K (LinearMap.ker (((unipotent lengths F K hquad).val.val - 1) ^ k).mulVecLin) =
      ∑ s, min (lengths s) k := by
  rw [unipotent_power_ker_eq]
  exact positiveElement_power_ker_finrank lengths k

theorem unipotent_power_kernel_increment (k : ℕ) :
    Module.finrank K (LinearMap.ker (((unipotent lengths F K hquad).val.val - 1) ^ (k + 1)).mulVecLin) =
      Module.finrank K (LinearMap.ker (((unipotent lengths F K hquad).val.val - 1) ^ k).mulVecLin) +
        (Finset.univ.filter (fun s => k < lengths s)).card := by
  simpa only [unipotent_power_ker_finrank, CenteredJordanPowerKernelR3.finrank_power_ker] using
    CenteredJordanPowerKernelR3.power_kernel_increment K lengths k

end Feit.CenteredUnitaryCayleyJordanR3
