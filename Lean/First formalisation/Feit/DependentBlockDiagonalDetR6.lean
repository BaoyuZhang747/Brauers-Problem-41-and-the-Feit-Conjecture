import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Pi.Units

/-! Literal dependent block diagonal matrices: determinant and the induced
injective homomorphism on general linear groups. No representation or
character comparison is assumed. -/

noncomputable section
open scoped BigOperators
namespace Feit.DependentBlockDiagonalDetR6

variable {B : Type*} [Fintype B] [DecidableEq B]
  (I : B → Type*) [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  (R : Type*) [CommRing R]

private def fiberEquiv (b : B) : {x : (Σ a, I a) // x.1 = b} ≃ I b where
  toFun x := cast (congrArg I x.property) x.val.2
  invFun i := ⟨⟨b, i⟩, rfl⟩
  left_inv := by rintro ⟨⟨a, i⟩, h⟩; cases h; rfl
  right_inv _ := rfl

theorem det_blockDiagonal (M : ∀ b, Matrix (I b) (I b) R) :
    (Matrix.blockDiagonal' M).det = ∏ b, (M b).det := by
  classical
  letI : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B)
    (Fintype.equivFin B).injective
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  apply Finset.prod_congr rfl
  intro b _
  have he : (Matrix.blockDiagonal' M).toSquareBlock Sigma.fst b =
      (M b).submatrix (fiberEquiv I b) (fiberEquiv I b) := by
    ext ⟨⟨a, i⟩, hi⟩ ⟨⟨c, j⟩, hj⟩
    cases hi
    cases hj
    simp [Matrix.toSquareBlock_def, fiberEquiv]
  rw [he, Matrix.det_submatrix_equiv_self]

def blockHom : (∀ b, Matrix.GeneralLinearGroup (I b) R) →*
    Matrix.GeneralLinearGroup (Σ b, I b) R :=
  (Units.map (Matrix.blockDiagonal'RingHom I R).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun b => Matrix (I b) (I b) R)).symm.toMonoidHom

theorem blockHom_val (g : ∀ b, Matrix.GeneralLinearGroup (I b) R) :
    (blockHom I R g).val = Matrix.blockDiagonal' (fun b => (g b).val) := rfl

theorem blockHom_injective : Function.Injective (blockHom I R) := by
  intro g h he
  have hv := congrArg Units.val he
  change Matrix.blockDiagonal' (fun b => (g b).val) =
    Matrix.blockDiagonal' (fun b => (h b).val) at hv
  have hh := Matrix.blockDiagonal'_injective hv
  funext b
  exact Units.ext (congrFun hh b)

theorem blockHom_det (g : ∀ b, Matrix.GeneralLinearGroup (I b) R) :
    Matrix.GeneralLinearGroup.det (blockHom I R g) =
      ∏ b, Matrix.GeneralLinearGroup.det (g b) := by
  apply Units.ext
  change (Matrix.blockDiagonal' (fun b => (g b).val)).det =
    ↑(∏ b, Matrix.GeneralLinearGroup.det (g b))
  simp only [Units.coe_prod]
  exact det_blockDiagonal I R _

end Feit.DependentBlockDiagonalDetR6
