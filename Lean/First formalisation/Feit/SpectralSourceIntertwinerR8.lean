import Feit.MatrixInverseDualConjugacyR8
import Feit.InnerTwistFixedCoordinatesR6

/-! The actual intertwiner is assembled from the SAME normalization Lang
matrix T, the actual standard-fixed conjugator U, and the original source
Lang matrix H. Reversal matrices are retained literally. These are derived
matrix identities, not premises asserting a source or series comparison. -/
noncomputable section
namespace Feit.SpectralSourceIntertwinerR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
  (e p re rp : Equiv.Perm I) (b : Bool) (sigma : L ≃+* L)
  (T U H : GeneralLinearGroup I L)

def forwardMatrix : GeneralLinearGroup I L := T⁻¹*U*H

def primalMatrix : GeneralLinearGroup I L :=
  (permutationUnit L re)⁻¹*forwardMatrix I L T U H

variable (hT : T⁻¹*matrixAction L sigma b T=permutationUnit L e⁻¹)
  (hU : matrixAction L sigma b U=U)
  (hH : matrixAction L sigma b H=H*permutationUnit L p)

include hT hU hH in
theorem forward_equation :
    permutationUnit L e⁻¹*matrixAction L sigma b (forwardMatrix I L T U H)=
      forwardMatrix I L T U H*permutationUnit L p := by
  rw [forwardMatrix,map_mul,map_mul,map_inv,
    InnerTwistFixedCoordinatesR6.solution_equation
      (matrixAction L sigma b) (permutationUnit L e⁻¹) T hT,hU,hH]
  group

include hT hU hH in
theorem primal_equation (he : re*e*re⁻¹=e⁻¹) :
    permutationUnit L e*matrixAction L sigma b (primalMatrix I L re T U H)=
      primalMatrix I L re T U H*permutationUnit L p := by
  have hre : permutationUnit L re*permutationUnit L e=
      (permutationUnit L e)⁻¹*permutationUnit L re := by
    simpa only [permutationUnit,map_mul,map_inv] using congrArg (permutationUnit L)
      (BlockReversalMatrixTransportR7.permutation_intertwines I e re he)
  have hleft : permutationUnit L e*(permutationUnit L re)⁻¹=
      (permutationUnit L re)⁻¹*permutationUnit L e⁻¹ := by
    rw [show permutationUnit L e⁻¹=(permutationUnit L e)⁻¹ from
      map_inv (Matrix.permMatrixHom (R := L) (n := I)).toHomUnits e]
    calc
      _=(permutationUnit L re)⁻¹*(permutationUnit L re*permutationUnit L e)*
          (permutationUnit L re)⁻¹ := by group
      _=(permutationUnit L re)⁻¹*((permutationUnit L e)⁻¹*permutationUnit L re)*
          (permutationUnit L re)⁻¹ := by rw [hre]
      _=_ := by group
  simp only [primalMatrix,map_mul,map_inv,matrixAction_permutation]
  calc
    _=(permutationUnit L e*(permutationUnit L re)⁻¹)*
        matrixAction L sigma b (forwardMatrix I L T U H) := by group
    _=(permutationUnit L re)⁻¹*(permutationUnit L e⁻¹*
        matrixAction L sigma b (forwardMatrix I L T U H)) := by rw [hleft]; group
    _=(permutationUnit L re)⁻¹*(forwardMatrix I L T U H*permutationUnit L p) := by
      rw [forward_equation I L e p b sigma T U H hT hU hH]
    _=_ := by group

theorem dualMatrix_eq :
    MatrixInverseDualConjugacyR8.dualMatrix I L re rp (primalMatrix I L re T U H)=
      forwardMatrix I L T U H*(permutationUnit L rp)⁻¹ := by
  simp only [MatrixInverseDualConjugacyR8.dualMatrix,primalMatrix]
  group

theorem parameter_transport (s : GeneralLinearGroup I L) :
    MatrixInverseDualConjugacyR8.dualMatrix I L re rp (primalMatrix I L re T U H)*
      (permutationUnit L rp*s*(permutationUnit L rp)⁻¹)*
      (MatrixInverseDualConjugacyR8.dualMatrix I L re rp (primalMatrix I L re T U H))⁻¹=
    T⁻¹*(U*(H*s*H⁻¹)*U⁻¹)*T := by
  rw [dualMatrix_eq]
  simp only [forwardMatrix]
  group

end Feit.SpectralSourceIntertwinerR8
