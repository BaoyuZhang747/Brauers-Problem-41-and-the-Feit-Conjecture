import Feit.ConductorWidthParityDet
import Feit.ConductorWidthWeilDescent

/-! Coefficient and coordinate transport of the canonical parity
determinant normalization. All determinant comparisons are on the full
finite coordinate space through the proved plus-fill polynomial. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil

variable (d : ℕ)

def coefficientEnd (τ : ℂ ≃+* ℂ) :
    Module.End ℂ (Fin d → ℂ) ≃+* Module.End ℂ (Fin d → ℂ) :=
  (LinearMap.toMatrixAlgEquiv').toRingEquiv.trans
    (τ.mapMatrix.trans (LinearMap.toMatrixAlgEquiv').symm.toRingEquiv)

theorem coefficientEnd_matrix (τ : ℂ ≃+* ℂ) (T : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.toMatrix' (coefficientEnd d τ T) = (LinearMap.toMatrix' T).map τ := by
  change LinearMap.toMatrix' (Matrix.toLin' ((LinearMap.toMatrix' T).map τ)) = _
  exact LinearMap.toMatrix'_toLin' _

theorem coefficientEnd_representation {G : Type*} [Group G]
    (τ : ℂ ≃+* ℂ) (R : Representation ℂ G (Fin d → ℂ)) (g : G) :
    coefficientEnd d τ (R g) = coordinateScalarExtension τ.toRingHom R g := rfl

theorem coefficientEnd_smul (τ : ℂ ≃+* ℂ) (c : ℂ) (T : Module.End ℂ (Fin d → ℂ)) :
    coefficientEnd d τ (c • T) = τ c • coefficientEnd d τ T := by
  apply (LinearMap.toMatrixAlgEquiv').injective
  change LinearMap.toMatrix' (coefficientEnd d τ (c • T)) =
    LinearMap.toMatrix' (τ c • coefficientEnd d τ T)
  rw [coefficientEnd_matrix, map_smul, map_smul,
    coefficientEnd_matrix]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem coefficientEnd_det (τ : ℂ ≃+* ℂ) (T : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.det (coefficientEnd d τ T) = τ (LinearMap.det T) := by
  rw [← LinearMap.det_toMatrix', coefficientEnd_matrix]
  exact (τ.map_det (LinearMap.toMatrix' T)).symm.trans
    (congrArg τ (LinearMap.det_toMatrix' T))

theorem coefficientEnd_plusProjection (τ : ℂ ≃+* ℂ) (J : Module.End ℂ (Fin d → ℂ)) :
    coefficientEnd d τ (plusProjection J) = plusProjection (coefficientEnd d τ J) := by
  simp only [plusProjection, coefficientEnd_smul, map_add, map_one, map_div₀, map_ofNat]

theorem coefficientEnd_plusFill (τ : ℂ ≃+* ℂ) (J T : Module.End ℂ (Fin d → ℂ)) :
    coefficientEnd d τ (plusFill J T) =
      plusFill (coefficientEnd d τ J) (coefficientEnd d τ T) := by
  simp only [plusFill, map_add, map_mul, map_sub, map_one, coefficientEnd_plusProjection]

theorem coefficientEnd_normalization (τ : ℂ ≃+* ℂ) (J T : Module.End ℂ (Fin d → ℂ))
    (h : LinearMap.det (plusFill J T) ^ 2 = LinearMap.det T) :
    LinearMap.det (plusFill (coefficientEnd d τ J) (coefficientEnd d τ T)) ^ 2 =
      LinearMap.det (coefficientEnd d τ T) := by
  rw [← coefficientEnd_plusFill, coefficientEnd_det, coefficientEnd_det, ← map_pow, h]

section Linear
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem conjugation_plusProjection (e : V ≃ₗ[ℂ] W) (J : Module.End ℂ V) :
    e.conjAlgEquiv ℂ (plusProjection J) = plusProjection (e.conjAlgEquiv ℂ J) := by
  simp only [plusProjection, map_smul, map_add, map_one]

theorem conjugation_plusFill (e : V ≃ₗ[ℂ] W) (J T : Module.End ℂ V) :
    e.conjAlgEquiv ℂ (plusFill J T) = plusFill (e.conjAlgEquiv ℂ J) (e.conjAlgEquiv ℂ T) := by
  simp only [plusFill, map_add, map_mul, map_sub, map_one, conjugation_plusProjection]

theorem conjugation_det (e : V ≃ₗ[ℂ] W) (T : Module.End ℂ V) :
    LinearMap.det (e.conjAlgEquiv ℂ T) = LinearMap.det T :=
  LinearMap.det_conj T e

theorem conjugation_normalization (e : V ≃ₗ[ℂ] W) (J T : Module.End ℂ V)
    (h : LinearMap.det (plusFill J T) ^ 2 = LinearMap.det T) :
    LinearMap.det (plusFill (e.conjAlgEquiv ℂ J) (e.conjAlgEquiv ℂ T)) ^ 2 =
      LinearMap.det (e.conjAlgEquiv ℂ T) := by
  rw [← conjugation_plusFill, conjugation_det, conjugation_det]
  exact h

end Linear
end Feit.ConductorWidthWeil
