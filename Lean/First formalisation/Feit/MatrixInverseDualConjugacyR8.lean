import Feit.MatrixFrobeniusConjugacyR8
import Feit.BlockReversalMatrixTransportR7

/-! The two SAME permutation reversals turn an actual primal Frobenius
intertwiner into the inverse-permutation dual intertwiner. Neither reversal
is assumed involutive. The dual fixed-group map is exposed contravariantly,
as the inverse of literal conjugation by the derived dual matrix. -/
noncomputable section
namespace Feit.MatrixInverseDualConjugacyR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open WeightCentralizerFrobeniusPowerR6 LangFixedTransporterR3
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
  (e p re rp : Equiv.Perm I)
  (he : re*e*re⁻¹=e⁻¹) (hp : rp*p*rp⁻¹=p⁻¹)
  (b : Bool) (sigma : L ≃+* L) (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e*matrixAction L sigma b C=C*permutationUnit L p)

def dualMatrix : GeneralLinearGroup I L :=
  permutationUnit L re*C*(permutationUnit L rp)⁻¹

include he hp hC in
theorem dual_equation :
    permutationUnit L e⁻¹*matrixAction L sigma b (dualMatrix I L re rp C)=
      dualMatrix I L re rp C*permutationUnit L p⁻¹ := by
  have hre : permutationUnit L re*permutationUnit L e=
      (permutationUnit L e)⁻¹*permutationUnit L re := by
    simpa only [permutationUnit,map_mul,map_inv] using congrArg (permutationUnit L)
      (BlockReversalMatrixTransportR7.permutation_intertwines I e re he)
  have hrp : permutationUnit L rp*permutationUnit L p=
      (permutationUnit L p)⁻¹*permutationUnit L rp := by
    simpa only [permutationUnit,map_mul,map_inv] using congrArg (permutationUnit L)
      (BlockReversalMatrixTransportR7.permutation_intertwines I p rp hp)
  have hp' : permutationUnit L p*(permutationUnit L rp)⁻¹=
      (permutationUnit L rp)⁻¹*(permutationUnit L p)⁻¹ := by
    calc
      _=(permutationUnit L rp)⁻¹*(permutationUnit L rp*permutationUnit L p)*
          (permutationUnit L rp)⁻¹ := by group
      _=(permutationUnit L rp)⁻¹*((permutationUnit L p)⁻¹*permutationUnit L rp)*
          (permutationUnit L rp)⁻¹ := by rw [hrp]
      _=_ := by group
  have pinv (q : Equiv.Perm I) : permutationUnit L q⁻¹=(permutationUnit L q)⁻¹ :=
    map_inv (Matrix.permMatrixHom (R := L) (n := I)).toHomUnits q
  simp only [dualMatrix,map_mul,map_inv,matrixAction_permutation,pinv]
  calc
    _=((permutationUnit L e)⁻¹*permutationUnit L re)*matrixAction L sigma b C*
        (permutationUnit L rp)⁻¹ := by group
    _=(permutationUnit L re*permutationUnit L e)*matrixAction L sigma b C*
        (permutationUnit L rp)⁻¹ := by rw [hre]
    _=permutationUnit L re*(permutationUnit L e*matrixAction L sigma b C)*
        (permutationUnit L rp)⁻¹ := by group
    _=permutationUnit L re*(C*permutationUnit L p)*(permutationUnit L rp)⁻¹ := by rw [hC]
    _=permutationUnit L re*C*(permutationUnit L p*(permutationUnit L rp)⁻¹) := by group
    _=permutationUnit L re*C*((permutationUnit L rp)⁻¹*(permutationUnit L p)⁻¹) := by rw [hp']
    _=_ := by group

include he hp hC in
theorem dual_square (g : GeneralLinearGroup I L) :
    ambient I L e⁻¹ b sigma (dualMatrix I L re rp C*g*(dualMatrix I L re rp C)⁻¹)=
      dualMatrix I L re rp C*ambient I L p⁻¹ b sigma g*(dualMatrix I L re rp C)⁻¹ :=
  MatrixFrobeniusConjugacyR8.matrix_square I L e⁻¹ p⁻¹ b sigma _
    (dual_equation I L e p re rp he hp b sigma C hC) g

def contravariantDual :
    fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e⁻¹ b sigma) ≃*
      fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L p⁻¹ b sigma) :=
  (MatrixFrobeniusConjugacyR8.projectiveEquiv I L e⁻¹ p⁻¹ b sigma
    (dualMatrix I L re rp C) (dual_equation I L e p re rp he hp b sigma C hC)).symm

theorem contravariantDual_val
    (x : fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L e⁻¹ b sigma)) :
    (contravariantDual I L e p re rp he hp b sigma C hC x).val=
      (ProjGenLinGroup.mk (dualMatrix I L re rp C))⁻¹*x.val*
        ProjGenLinGroup.mk (dualMatrix I L re rp C) := rfl

theorem contravariantDual_symm_val
    (x : fixedSubgroup (ProjectiveMatrixFrobeniusR7.action I L p⁻¹ b sigma)) :
    ((contravariantDual I L e p re rp he hp b sigma C hC).symm x).val=
      ProjGenLinGroup.mk (dualMatrix I L re rp C)*x.val*
        (ProjGenLinGroup.mk (dualMatrix I L re rp C))⁻¹ := rfl

end Feit.MatrixInverseDualConjugacyR8
