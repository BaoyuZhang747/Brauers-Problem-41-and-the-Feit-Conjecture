import Feit.CenteredLinearScalarCentralizerR5
import Feit.JordanStringMatrixReindexR3

/-!
The literal restriction to a subfamily of centered strings has exactly the
centered weights and Jordan operator of that subfamily. The concrete index
equivalence transports every positive filtered subgroup and the unchanged
trace character. No radical, Heisenberg character or value is an input.
-/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.CenteredSubfamilyCoordinatesR5
open CenteredJordanSumR2 MatrixWeightTracePairingR2
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable {S : Type*} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ) (P : S → Prop) [DecidablePred P]

abbrev sublengths (s : {s : S // P s}) : ℕ := lengths s.val
abbrev SubIndex := {i : Index lengths // P i.1}

def indexEquiv : Index (sublengths lengths P) ≃ SubIndex lengths P where
  toFun i := ⟨⟨i.1.val, i.2⟩, i.1.property⟩
  invFun i := ⟨⟨i.val.1, i.property⟩, i.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def restrictedWeights (i : SubIndex lengths P) : ℤ := weights lengths i.val

@[simp] theorem weights_indexEquiv (i : Index (sublengths lengths P)) :
    restrictedWeights lengths P (indexEquiv lengths P i) =
      weights (sublengths lengths P) i := rfl

variable (K : Type*) [Field K]

def restrictedShift : Matrix (SubIndex lengths P) (SubIndex lengths P) K :=
  (shiftOperator lengths K).submatrix Subtype.val Subtype.val

theorem shift_entry (i j : Index (sublengths lengths P)) :
    restrictedShift lengths P K (indexEquiv lengths P i) (indexEquiv lengths P j) =
      shiftOperator (sublengths lengths P) K i j := by
  rcases i with ⟨⟨s, hs⟩, i⟩
  rcases j with ⟨⟨t, ht⟩, j⟩
  by_cases hst : s = t
  · subst t
    simp [restrictedShift, indexEquiv, shiftOperator, Matrix.blockDiagonal'_apply]
  · have hsub : (⟨s, hs⟩ : {s // P s}) ≠ ⟨t, ht⟩ := fun h => hst (congrArg Subtype.val h)
    simp [restrictedShift, indexEquiv, shiftOperator, Matrix.blockDiagonal'_apply, hst, hsub]

def matrixEquiv : Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K ≃ₐ[K]
    Matrix (SubIndex lengths P) (SubIndex lengths P) K :=
  Matrix.reindexAlgEquiv K K (indexEquiv lengths P)

@[simp] theorem matrixEquiv_apply
    (X : Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K)
    (i j : Index (sublengths lengths P)) :
    matrixEquiv lengths P K X (indexEquiv lengths P i) (indexEquiv lengths P j) = X i j := by
  simp [matrixEquiv, Matrix.reindex_apply]

theorem matrixEquiv_shift :
    matrixEquiv lengths P K (shiftOperator (sublengths lengths P) K) =
      restrictedShift lengths P K := by
  ext i j
  obtain ⟨i, rfl⟩ := (indexEquiv lengths P).surjective i
  obtain ⟨j, rfl⟩ := (indexEquiv lengths P).surjective j
  rw [matrixEquiv_apply, shift_entry]

theorem restrictedShift_mem_grade :
    restrictedShift lengths P K ∈ grade K (restrictedWeights lengths P) (-2) := by
  intro i j hij
  exact shiftOperator_mem_grade lengths K i.val j.val hij

theorem filtration_iff (t : ℤ)
    (X : Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K) :
    matrixEquiv lengths P K X ∈ filtration K (restrictedWeights lengths P) t ↔
      X ∈ filtration K (weights (sublengths lengths P)) t := by
  constructor
  · intro h i j hij
    have he := h (indexEquiv lengths P i) (indexEquiv lengths P j) hij
    simpa only [matrixEquiv_apply] using he
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (indexEquiv lengths P).surjective i
    obtain ⟨j, rfl⟩ := (indexEquiv lengths P).surjective j
    rw [matrixEquiv_apply]
    exact h i j hij

theorem trace (X : Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K) :
    Matrix.trace (matrixEquiv lengths P K X) = Matrix.trace X := by
  unfold Matrix.trace
  symm
  apply Fintype.sum_equiv (indexEquiv lengths P)
  intro i
  exact (matrixEquiv_apply lengths P K X i i).symm

def unitEquiv : (Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K)ˣ ≃*
    (Matrix (SubIndex lengths P) (SubIndex lengths P) K)ˣ :=
  Units.mapEquiv (matrixEquiv lengths P K).toRingEquiv.toMulEquiv

@[simp] theorem unitEquiv_val
    (u : (Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K)ˣ) :
    (unitEquiv lengths P K u).val = matrixEquiv lengths P K u.val := rfl

theorem unit_mem_iff (t : ℤ) (ht : 0 < t)
    (u : (Matrix (Index (sublengths lengths P)) (Index (sublengths lengths P)) K)ˣ) :
    unitEquiv lengths P K u ∈ unitSubgroup K (restrictedWeights lengths P) t ht ↔
      u ∈ unitSubgroup K (weights (sublengths lengths P)) t ht := by
  simp only [mem_unitSubgroup, unitEquiv_val]
  rw [← map_one (matrixEquiv lengths P K), ← map_sub]
  exact filtration_iff lengths P K t (u.val - 1)

def filtrationEquiv (t : ℤ) (ht : 0 < t) :
    unitSubgroup K (weights (sublengths lengths P)) t ht ≃*
      unitSubgroup K (restrictedWeights lengths P) t ht :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (unitEquiv lengths P K)
    (unit_mem_iff lengths P K t ht)

@[simp] theorem filtrationEquiv_val (t : ℤ) (ht : 0 < t)
    (u : unitSubgroup K (weights (sublengths lengths P)) t ht) :
    (filtrationEquiv lengths P K t ht u).val.val = matrixEquiv lengths P K u.val.val := rfl

theorem trace_shift_sub_one (t : ℤ) (ht : 0 < t)
    (u : unitSubgroup K (weights (sublengths lengths P)) t ht) :
    Matrix.trace (restrictedShift lengths P K *
      ((filtrationEquiv lengths P K t ht u).val.val - 1)) =
      Matrix.trace (shiftOperator (sublengths lengths P) K * (u.val.val - 1)) := by
  rw [filtrationEquiv_val, ← matrixEquiv_shift,
    ← map_one (matrixEquiv lengths P K), ← map_sub, ← map_mul, trace]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def restrictedTheta : WeightedUnipotentTraceCharacterR2.second
    (K := K) (restrictedWeights lengths P) →* ℂˣ :=
  WeightedUnipotentTraceCharacterR2.theta p (restrictedWeights lengths P)
    (restrictedShift lengths P K) (restrictedShift_mem_grade lengths P K)

theorem theta_transport (u : WeightedUnipotentTraceCharacterR2.second
    (K := K) (weights (sublengths lengths P))) :
    restrictedTheta lengths P K p (filtrationEquiv lengths P K 2 (by decide) u) =
      WeightedUnipotentTraceCharacterR2.theta p (weights (sublengths lengths P))
        (shiftOperator (sublengths lengths P) K) (shiftOperator_mem_grade _ K) u := by
  apply Units.ext
  rw [restrictedTheta, WeightedUnipotentTraceCharacterR2.theta_apply,
    WeightedUnipotentTraceCharacterR2.theta_apply, trace_shift_sub_one]

end Feit.CenteredSubfamilyCoordinatesR5
