import Feit.InvariantLowerCyclotomicModelR13

/-! Linear operators from the SAME finite cover model. Their matrix action,
normal restriction, multiplication and covariance are those of the already
constructed projective matrices. -/
noncomputable section
namespace Feit.InvariantLowerCoefficientOperatorsR13
open CentralCocycleExtension (baseSection baseSection_one)
open ProjectiveMatrixDuality
  InvariantLowerFiniteCoverR13 InvariantLowerCyclotomicModelR13

variable {H V : Type} [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (L : Subgroup H) [L.Normal]
  (τ : Representation ℂ L V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : L,
    τ.character (Feit.conjugationAction L h l) = τ.character l)
  (hB : BrauerRealisationInput (Cover L τ hinv))

local notation "K" => cyclotomicClosure
local notation "W" => Fin (Module.finrank ℂ V) → K

def operator (h : H) : (Module.End K W)ˣ :=
  (coverModel L τ hinv hB).asGroupHom (baseSection L (cocycle L τ hinv) h)

theorem operator_matrix (h : H) :
    LinearMap.toMatrixAlgEquiv' (operator L τ hinv hB h : Module.End K W) =
      (projective L τ hinv hB h : Matrix (Fin (Module.finrank ℂ V))
        (Fin (Module.finrank ℂ V)) K) := rfl

theorem matrix_action (h : H) (v : W) :
    Matrix.mulVec (projective L τ hinv hB h : Matrix (Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V)) K) v =
      (operator L τ hinv hB h : Module.End K W) v := by
  rw [← operator_matrix]
  exact LinearMap.toMatrix'_mulVec _ _

@[simp] theorem operator_one : operator L τ hinv hB 1 = 1 := by
  unfold operator
  rw [baseSection_one, map_one]

@[simp] theorem operator_normal (l : L) :
    (operator L τ hinv hB l.val : Module.End K W) = normal L τ hinv hB l := rfl

theorem operator_mul (h k : H) :
    (operator L τ hinv hB h : Module.End K W) * operator L τ hinv hB k =
      (coefficientInclusion L τ hinv
        (cocycle L τ hinv (QuotientGroup.mk' L h) (QuotientGroup.mk' L k)) : K) •
          (operator L τ hinv hB (h * k) : Module.End K W) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  simpa only [map_mul, map_smul, operator_matrix, Units.val_mul,
    scalar_coe, Matrix.smul_mul, one_mul] using
    congrArg (fun A : (Matrix (Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V)) K)ˣ => A.val)
      (projective_mul L τ hinv hB h k)

theorem operator_covariance (h : H) (l : L) :
    (operator L τ hinv hB h : Module.End K W) * normal L τ hinv hB l =
      normal L τ hinv hB (Feit.conjugationAction L h l) *
        (operator L τ hinv hB h : Module.End K W) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  simpa only [map_mul, operator_matrix, Units.val_mul, representationMatrixOver_coe] using
    congrArg (fun A : (Matrix (Fin (Module.finrank ℂ V))
      (Fin (Module.finrank ℂ V)) K)ˣ => A.val)
      (projective_covariance L τ hinv hB h l)

def operatorEquiv (h : H) : W ≃ₗ[K] W :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (operator L τ hinv hB h)

theorem operatorEquiv_apply (h : H) (v : W) :
    operatorEquiv L τ hinv hB h v = (operator L τ hinv hB h : Module.End K W) v := rfl

theorem operatorEquiv_covariance (h : H) (l : L) (v : W) :
    operatorEquiv L τ hinv hB h (normal L τ hinv hB l v) =
      normal L τ hinv hB (Feit.conjugationAction L h l)
        (operatorEquiv L τ hinv hB h v) :=
  LinearMap.congr_fun (operator_covariance L τ hinv hB h l) v

end Feit.InvariantLowerCoefficientOperatorsR13
