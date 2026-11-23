import Feit.SourceOptionalWordActionR8
import Feit.MatrixGraphFieldWordR7
import Feit.BlockReversalMatrixTransportR7

/-! Literal matrix and group cancellation for the whole optional word.
These identities construct no subgroup membership for the compensator. -/
noncomputable section
namespace Feit.SourceOptionalWordMatrixR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7

theorem ambient_eq (I L : Type*) [Fintype I] [DecidableEq I] [Field L]
    (v : Equiv.Perm I) (b : Bool) (sigma : L≃+*L) (x : GeneralLinearGroup I L) :
    WeightCentralizerFrobeniusPowerR6.ambient I L v b sigma x=
      permutationUnit L v*matrixAction L sigma b x*(permutationUnit L v)⁻¹ := by
  cases b <;> exact BlockReversalMatrixTransportR7.reindex_conjugation I L v _

theorem conjugator_action {G : Type*} [Group G] (H P : G) (a : MulAut G) (x : G) :
    (H*P*(a H)⁻¹)*a (H*x*H⁻¹)*(H*P*(a H)⁻¹)⁻¹=
      H*(P*a x*P⁻¹)*H⁻¹ := by
  simp only [map_mul,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,
    inv_mul_cancel_left,mul_inv_cancel_left]

theorem compensate {G H : Type*} [Group G] [Group H]
    (J : G→*MulAut H) (g d : G) (B : MulAut H) :
    J (g*d⁻¹)*(J d*B)=J g*B := by
  rw [map_mul,map_inv]
  simp only [mul_assoc,inv_mul_cancel_left]

end Feit.SourceOptionalWordMatrixR8
