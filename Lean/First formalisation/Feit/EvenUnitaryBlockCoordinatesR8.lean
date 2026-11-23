import Feit.MarkedUnitaryLeviFactorsR6
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The actual two-block even-cycle eigenbasis has a one-step unitary
rotation. Its wrap uses the genuine q-squared regular cocycle; no return
permutation is discarded. The middle block is literally empty. -/

noncomputable section
open scoped Classical
namespace Feit.EvenUnitaryBlockCoordinatesR8
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open MarkedUnitaryHyperbolicFormR6

def rotation (s : ℕ) : Equiv.Perm (Index s 0) where
  toFun
    | .inl i => .inr (.inr i)
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr i) => .inl (finRotate s i)
  invFun
    | .inl i => .inr (.inr ((finRotate s).symm i))
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr i) => .inl i
  left_inv i := by
    rcases i with i | (i | i)
    · rfl
    · exact Fin.elim0 i
    · exact congrArg (fun j : Fin s => (Sum.inr (Sum.inr j) : Index s 0))
        ((finRotate s).symm_apply_apply i)
  right_inv i := by
    rcases i with i | (i | i)
    · exact congrArg (fun j : Fin s => (Sum.inl j : Index s 0))
        ((finRotate s).apply_symm_apply i)
    · exact Fin.elim0 i
    · rfl

variable (L : Type*) [Field L] (σ : L ≃+* L) (s : ℕ)

theorem graph_assemble (g : Factors L s 0) :
    inverseTranspose (coefficients σ (assembleUnit L s 0 g)) =
      assembleUnit L s 0
        (inverseTranspose (coefficients σ g.1), 1,
          inverseTranspose (coefficients σ g.2.2)) := by
  apply Units.ext
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | rfl | exact σ.map_zero

def eigenbasis (V : GeneralLinearGroup (Fin s) L) : GeneralLinearGroup (Index s 0) L :=
  assembleUnit L s 0 (V, 1, inverseTranspose (coefficients σ V))

theorem graph_twice (V : GeneralLinearGroup (Fin s) L) :
    inverseTranspose (coefficients σ (inverseTranspose (coefficients σ V))) =
      coefficients σ (coefficients σ V) := by
  apply Units.ext
  ext i j
  rfl

theorem eigenbasis_cocycle (V : GeneralLinearGroup (Fin s) L)
    (hV : coefficients σ (coefficients σ V) = (permutationUnit L (finRotate s))⁻¹ * V) :
    inverseTranspose (coefficients σ (eigenbasis L σ s V)) * formUnit L s 0 =
      (permutationUnit L (rotation s))⁻¹ * eigenbasis L σ s V := by
  unfold eigenbasis
  rw [graph_assemble, graph_twice, hV]
  apply Units.ext
  change (assemble L s 0 (inverseTranspose (coefficients σ V)).val 1
      (((finRotate s).toPEquiv.toMatrix : Matrix (Fin s) (Fin s) L) * V.val)) *
      ((reversal s 0).toPEquiv.toMatrix : Matrix (Index s 0) (Index s 0) L) =
    ((rotation s).toPEquiv.toMatrix : Matrix (Index s 0) (Index s 0) L) *
      assemble L s 0 V.val 1 (inverseTranspose (coefficients σ V)).val
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j | rfl

end Feit.EvenUnitaryBlockCoordinatesR8
