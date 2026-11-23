import Feit.MatrixPrimarySupportR3

/-! A nonsingular matrix has no primary contribution at zero. Its actual
nonzero primary support can therefore be indexed by units, without losing
any term in the dimension sum. -/

noncomputable section
universe u v
namespace Feit.MatrixUnitPrimarySupportR3
open MatrixPrimaryPartitionR3 MatrixPrimarySupportR3 MatrixEigenKernelCoefficientsR3
open NilpotentJordanBasisInputR3
open scoped BigOperators
variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]

theorem primaryPartition_zero (g : (Matrix I I K)ˣ) :
    primaryPartition hJordan g.val 0 = ⊥ := by
  apply (diagram_card_eq_zero _).mp
  rw [primaryPartition_card]
  change Module.finrank K (LinearMap.ker ((g.val - (0 : K) • 1) ^ Fintype.card I).mulVecLin) = 0
  have hz : (0 : K) • (1 : Matrix I I K) = 0 := zero_smul K _
  rw [hz, sub_zero]
  have hinj : Function.Injective (g.val ^ Fintype.card I).mulVecLin :=
    (MatrixSimilarityKernelsR3.unitLinearEquiv (g ^ Fintype.card I)).injective
  rw [LinearMap.ker_eq_bot.mpr hinj]
  exact finrank_bot K (I → K)

theorem support_ne_zero (g : (Matrix I I K)ˣ) (a : Support hJordan g.val) : a.val ≠ 0 := by
  intro ha
  exact a.property (ha ▸ primaryPartition_zero hJordan g)

theorem finite_unit_support (A : Matrix I I K) :
    Set.Finite {a : Kˣ | primaryPartition hJordan A (a : K) ≠ ⊥} :=
  (finite_primary_support hJordan A).preimage Units.val_injective.injOn

abbrev UnitSupport (A : Matrix I I K) :=
  {a : Kˣ // primaryPartition hJordan A (a : K) ≠ ⊥}

instance unitSupportFintype (A : Matrix I I K) : Fintype (UnitSupport hJordan A) :=
  (finite_unit_support hJordan A).fintype

def unitSupportEquiv (g : (Matrix I I K)ˣ) : UnitSupport hJordan g.val ≃ Support hJordan g.val where
  toFun a := ⟨a.val.val, a.property⟩
  invFun a := ⟨Units.mk0 a.val (support_ne_zero hJordan g a), a.property⟩
  left_inv a := by apply Subtype.ext; apply Units.ext; rfl
  right_inv _ := rfl

theorem sum_unit_primary_cards [IsAlgClosed K] (g : (Matrix I I K)ˣ) :
    (∑ a : UnitSupport hJordan g.val, (primaryPartition hJordan g.val (a.val : K)).card) =
      Fintype.card I := by
  rw [Fintype.sum_equiv (unitSupportEquiv hJordan g)
    (fun a => (primaryPartition hJordan g.val (a.val : K)).card)
    (fun a => (primaryPartition hJordan g.val a.val).card) (fun _ => rfl)]
  exact sum_primary_cards hJordan g.val

end Feit.MatrixUnitPrimarySupportR3
