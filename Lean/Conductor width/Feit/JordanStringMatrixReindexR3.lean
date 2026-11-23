import Feit.JordanStringReindexR3
import Feit.WeightedUnipotentSubgroupsR2
import Feit.FiniteHeisenbergIsomorphismR3
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Literal matrix and positive-filtration transport under reordering equal
Jordan strings. The actual lowering matrix, weights and unchanged matrix
trace are preserved by the constructed coordinate permutation. -/

noncomputable section
namespace Feit.JordanStringMatrixReindexR3
open CenteredJordanSumR2 JordanStringReindexR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable (K : Type*) [Field K]
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

def matrixEquiv : Matrix (Index lengths') (Index lengths') K ≃ₐ[K]
    Matrix (Index lengths) (Index lengths) K :=
  Matrix.reindexAlgEquiv K K (indexEquiv lengths lengths' e hlen)

@[simp] theorem matrixEquiv_apply (X : Matrix (Index lengths') (Index lengths') K)
    (i j : Index lengths') :
    matrixEquiv K lengths lengths' e hlen X
      (indexEquiv lengths lengths' e hlen i) (indexEquiv lengths lengths' e hlen j) = X i j := by
  simp [matrixEquiv, Matrix.reindex_apply]

theorem matrixEquiv_shift :
    matrixEquiv K lengths lengths' e hlen (shiftOperator lengths' K) = shiftOperator lengths K := by
  ext i j
  obtain ⟨i, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective i
  obtain ⟨j, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective j
  rw [matrixEquiv_apply]
  exact shift_entry K lengths lengths' e hlen i j

theorem weight_eq (i : Index lengths') :
    weights lengths (indexEquiv lengths lengths' e hlen i) = weights lengths' i := by
  rcases i with ⟨t, i⟩
  simp only [weights, indexEquiv_apply, CenteredJordanStringsR2.weight, hlen]
  rfl

theorem filtration_iff (a : ℤ) (X : Matrix (Index lengths') (Index lengths') K) :
    matrixEquiv K lengths lengths' e hlen X ∈ filtration K (weights lengths) a ↔
      X ∈ filtration K (weights lengths') a := by
  constructor
  · intro h i j hij
    have hh := h (indexEquiv lengths lengths' e hlen i) (indexEquiv lengths lengths' e hlen j)
      (by simpa only [weight_eq] using hij)
    simpa only [matrixEquiv_apply] using hh
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective i
    obtain ⟨j, rfl⟩ := (indexEquiv lengths lengths' e hlen).surjective j
    rw [matrixEquiv_apply]
    exact h i j (by simpa only [weight_eq] using hij)

theorem trace (X : Matrix (Index lengths') (Index lengths') K) :
    Matrix.trace (matrixEquiv K lengths lengths' e hlen X) = Matrix.trace X := by
  unfold Matrix.trace
  exact Fintype.sum_equiv (indexEquiv lengths lengths' e hlen).symm _ _ (fun i => rfl)

def unitEquiv : (Matrix (Index lengths') (Index lengths') K)ˣ ≃*
    (Matrix (Index lengths) (Index lengths) K)ˣ :=
  Units.mapEquiv (matrixEquiv K lengths lengths' e hlen).toRingEquiv.toMulEquiv

@[simp] theorem unitEquiv_val (u : (Matrix (Index lengths') (Index lengths') K)ˣ) :
    (unitEquiv K lengths lengths' e hlen u).val = matrixEquiv K lengths lengths' e hlen u.val := rfl

theorem unit_mem_iff (a : ℤ) (ha : 0 < a)
    (u : (Matrix (Index lengths') (Index lengths') K)ˣ) :
    unitEquiv K lengths lengths' e hlen u ∈ unitSubgroup K (weights lengths) a ha ↔
      u ∈ unitSubgroup K (weights lengths') a ha := by
  simp only [mem_unitSubgroup, unitEquiv_val]
  rw [← map_one (matrixEquiv K lengths lengths' e hlen), ← map_sub]
  exact filtration_iff K lengths lengths' e hlen a (u.val - 1)

def filtrationEquiv (a : ℤ) (ha : 0 < a) :
    unitSubgroup K (weights lengths') a ha ≃* unitSubgroup K (weights lengths) a ha :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (unitEquiv K lengths lengths' e hlen)
    (unit_mem_iff K lengths lengths' e hlen a ha)

@[simp] theorem filtrationEquiv_val (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K (weights lengths') a ha) :
    (filtrationEquiv K lengths lengths' e hlen a ha u).val = unitEquiv K lengths lengths' e hlen u.val := rfl

theorem trace_shift_sub_one (u : (Matrix (Index lengths') (Index lengths') K)ˣ) :
    Matrix.trace (shiftOperator lengths K * ((unitEquiv K lengths lengths' e hlen u).val - 1)) =
      Matrix.trace (shiftOperator lengths' K * (u.val - 1)) := by
  rw [unitEquiv_val, ← matrixEquiv_shift K lengths lengths' e hlen,
    ← map_one (matrixEquiv K lengths lengths' e hlen), ← map_sub, ← map_mul]
  exact trace K lengths lengths' e hlen _

end Feit.JordanStringMatrixReindexR3
