import Feit.MatrixPrimaryPartitionR3
import Feit.PrimaryEigenspaceDecompositionR3

/-! Actual finite primary support and dimension exhaustion. Only nilpotent
Jordan-basis existence is a published input. Exhaustion uses the proved
primary-space direct sum over an algebraically closed coefficient field. -/

noncomputable section
universe u v
namespace Feit.MatrixPrimarySupportR3
open MatrixPrimaryPartitionR3 MatrixGeneralizedEigenNilpotentR3
open NilpotentJordanBasisInputR3
open scoped BigOperators

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]

theorem diagram_card_eq_zero (μ : YoungDiagram) : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.card, Finset.card_eq_zero, YoungDiagram.ext_iff, YoungDiagram.cells_bot]

theorem primaryPartition_card_dimension (A : Matrix I I K) (a : K) :
    (primaryPartition hJordan A a).card = Module.finrank K (space A a) := by
  rw [primaryPartition_card, finrank_space_profile]

theorem primaryPartition_eq_bot_iff (A : Matrix I I K) (a : K) :
    primaryPartition hJordan A a = ⊥ ↔ space A a = ⊥ := by
  rw [← diagram_card_eq_zero, primaryPartition_card_dimension, Submodule.finrank_eq_zero]

theorem finite_primary_support (A : Matrix I I K) :
    Set.Finite {a | primaryPartition hJordan A a ≠ ⊥} := by
  apply (PrimaryEigenspaceDecompositionR3.finite_primary_support A.mulVecLin).subset
  intro a ha hb
  exact ha ((primaryPartition_eq_bot_iff hJordan A a).mpr hb)

abbrev Support (A : Matrix I I K) := {a : K // primaryPartition hJordan A a ≠ ⊥}

instance supportFintype (A : Matrix I I K) : Fintype (Support hJordan A) :=
  (finite_primary_support hJordan A).fintype

def supportEquiv (A : Matrix I I K) :
    Support hJordan A ≃ PrimaryEigenspaceDecompositionR3.Support A.mulVecLin where
  toFun a := ⟨a.val, by intro h; exact a.property ((primaryPartition_eq_bot_iff hJordan A a.val).mpr h)⟩
  invFun a := ⟨a.val, by intro h; exact a.property ((primaryPartition_eq_bot_iff hJordan A a.val).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_primary_cards [IsAlgClosed K] (A : Matrix I I K) :
    (∑ a : Support hJordan A, (primaryPartition hJordan A a.val).card) = Fintype.card I := by
  calc
    _ = ∑ a : PrimaryEigenspaceDecompositionR3.Support A.mulVecLin,
        Module.finrank K (space A a.val) :=
      Fintype.sum_equiv (supportEquiv hJordan A) _ _ (fun a =>
        primaryPartition_card_dimension hJordan A a.val)
    _ = Module.finrank K (I → K) :=
      PrimaryEigenspaceDecompositionR3.sum_primary_dimensions A.mulVecLin
    _ = Fintype.card I := Module.finrank_fintype_fun_eq_card K

end Feit.MatrixPrimarySupportR3

