import Feit.CliffordHom
import Feit.MatchedTensorFixedness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Actual projective matrix units with normal restriction give a Clifford extension. -/
noncomputable section

namespace Feit.MatrixCliffordExtension
open Feit.ProjectiveCochains Feit.MatchedTensorFixedness

variable {K L G ι : Type*} [Field K] [Field L] [Group G]
  [Fintype ι] [DecidableEq ι] {N : Subgroup G} [N.Normal]
  (φ : K →+* L) (ρ : Representation L N (ι → L))
  (f : G ⧸ N → G ⧸ N → Kˣ) (A : G → (Matrix ι ι K)ˣ)
  (hf : IsNormalized f)
  (hA : HasMatrixFactor (fun g h => f (QuotientGroup.mk' N g) (QuotientGroup.mk' N h))
    (fun g => (A g : Matrix ι ι K)))
  (hN : ∀ n : N, (matrixUnitMap φ (A (n : G)) : Matrix ι ι L) =
    LinearMap.toMatrixAlgEquiv' (ρ n))

/-- The projective operators are literally the coefficient-mapped matrix units. -/
def ofMappedMatrices : CliffordHom.Extension N ρ where
  projective g := (Matrix.GeneralLinearGroup.toLin (matrixUnitMap φ (A g))).toLinearEquiv
  factor q r := unitMap φ (f q r)
  normalized := ⟨fun q => by simp [hf.1 q], fun q => by simp [hf.2 q]⟩
  mul g h x := by
    have hm := matrixFactor_map φ _ (fun g => (A g : Matrix ι ι K)) hA g h
    have hl := congrArg (Matrix.toLinAlgEquiv' : Matrix ι ι L ≃ₐ[L] Module.End L (ι → L)) hm
    simp only [map_mul, map_smul] at hl
    exact LinearMap.congr_fun hl x
  normal n x := by
    change Matrix.toLinAlgEquiv' (matrixUnitMap φ (A (n : G)) : Matrix ι ι L) x = ρ n x
    rw [hN]
    exact congrArg (fun F : Module.End L (ι → L) => F x)
      (LinearMap.toMatrixAlgEquiv'.symm_apply_apply (ρ n))

@[simp] theorem projective_apply (g : G) (x : ι → L) :
    (ofMappedMatrices φ ρ f A hf hA hN).projective g x =
      Matrix.toLin' (matrixUnitMap φ (A g) : Matrix ι ι L) x := rfl

@[simp] theorem projective_matrix (g : G) :
    LinearMap.toMatrix' ((ofMappedMatrices φ ρ f A hf hA hN).projective g).toLinearMap =
      (matrixUnitMap φ (A g) : Matrix ι ι L) :=
  LinearMap.toMatrix'_toLin' _

@[simp] theorem factor_apply (q r : G ⧸ N) :
    (ofMappedMatrices φ ρ f A hf hA hN).factor q r = unitMap φ (f q r) := rfl

end Feit.MatrixCliffordExtension
