import Feit.CoefficientSemilinearReturn
import Feit.CoefficientProjectiveComparisonR2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The actual coefficient-return matrix gives a semilinear map over the
original field. Fixed normal traces then construct one quotient cochain and
one semilinear map, with the same map commuting with the normal action. -/
noncomputable section
namespace Feit.ProjectiveMatrixSemilinearR13
open ProjectiveMatrixDuality

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def matrixSemilinear (γ : K ≃+* K) (M : (Matrix I I K)ˣ) :
    (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K) :=
  (coordinateSemilinear γ).trans (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv

theorem matrixSemilinear_apply (γ : K ≃+* K) (M : (Matrix I I K)ˣ) (x : I → K) :
    matrixSemilinear γ M x = Matrix.mulVec (M : Matrix I I K) (γ ∘ x) := rfl

theorem matrixSemilinear_return (γ : K ≃+* K) (M Q : (Matrix I I K)ˣ) (c : K)
    (hM : (M : Matrix I I K) * (Q : Matrix I I K).map γ =
      c • (Q : Matrix I I K) * (M : Matrix I I K)) (x : I → K) :
    matrixSemilinear γ M ((Q : Matrix I I K).mulVec x) =
      c • (Q : Matrix I I K).mulVec (matrixSemilinear γ M x) := by
  rw [matrixSemilinear_apply, matrixSemilinear_apply]
  have hγ : γ ∘ (Q : Matrix I I K).mulVec x =
      ((Q : Matrix I I K).map γ).mulVec (γ ∘ x) := by
    funext i
    exact RingHom.map_mulVec γ.toRingHom (Q : Matrix I I K) x i
  rw [hγ, Matrix.mulVec_mulVec, hM, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

theorem matrixSemilinear_of_conjugation (γ : K ≃+* K)
    (S Q : (Matrix I I K)ˣ) (c : Kˣ)
    (hS : coefficient γ Q = scalar c * MulAut.conj S Q) (x : I → K) :
    matrixSemilinear γ S⁻¹ ((Q : Matrix I I K).mulVec x) =
      (c : K) • (Q : Matrix I I K).mulVec (matrixSemilinear γ S⁻¹ x) := by
  have hu : S⁻¹ * coefficient γ Q = scalar c * Q * S⁻¹ := by
    rw [hS, MulAut.conj_apply]
    calc
      S⁻¹ * (scalar c * (S * Q * S⁻¹)) = (S⁻¹ * scalar c) * S * Q * S⁻¹ := by
        simp only [mul_assoc]
      _ = (scalar c * S⁻¹) * S * Q * S⁻¹ := by
        rw [← (scalar_commute c S⁻¹).eq]
      _ = scalar c * Q * S⁻¹ := by simp only [mul_assoc, inv_mul_cancel, one_mul]
  apply matrixSemilinear_return γ S⁻¹ Q (c : K) _ x
  simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul]
    using congrArg Units.val hu

variable {H : Type*} [Group H] [Finite H] [Nonempty I]
  (L : Subgroup H) [L.Normal] (φ : K →+* ℂ)
  (ρ : Representation K L (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ)]

include φ in
theorem exists_projective_return
    (Q : H → (Matrix I I K)ˣ) (hQone : Q 1 = 1)
    (hQnormal : ∀ l : L, Q l.val = representationMatrixOver ρ l)
    (hQleft : ∀ (l : L) h, Q (l.val * h) = representationMatrixOver ρ l * Q h)
    (hQcov : ∀ h l, MulAut.conj (Q h) (representationMatrixOver ρ l) =
      representationMatrixOver ρ (conjugationAction L h l))
    (γ : K ≃+* K) (hfix : ∀ l, γ (ρ.character l) = ρ.character l) :
    ∃ v : H ⧸ L → Kˣ, ∃ T : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K),
      v 1 = 1 ∧ (∀ l x, T (ρ l x) = ρ l (T x)) ∧
      ∀ h x, T ((Q h : Matrix I I K).mulVec x) =
        (v (QuotientGroup.mk' L h) : K) • (Q h : Matrix I I K).mulVec (T x) := by
  obtain ⟨v, S, hv, hS⟩ := exists_coefficient_return_over L φ ρ Q hQone hQleft hQcov γ hfix
  let T := matrixSemilinear γ S⁻¹
  have hret (h : H) (x : I → K) : T ((Q h : Matrix I I K).mulVec x) =
      (v (QuotientGroup.mk' L h) : K) • (Q h : Matrix I I K).mulVec (T x) :=
    matrixSemilinear_of_conjugation γ S (Q h) (v (QuotientGroup.mk' L h)) (hS h) x
  refine ⟨v, T, hv, ?_, hret⟩
  intro l x
  have hl : QuotientGroup.mk' L (l : H) = 1 := (QuotientGroup.eq_one_iff _).mpr l.property
  have ht := hret l.val x
  rw [hl, hv, Units.val_one, one_smul, hQnormal] at ht
  change T ((LinearMap.toMatrix' (ρ l)).mulVec x) =
    (LinearMap.toMatrix' (ρ l)).mulVec (T x) at ht
  simpa only [LinearMap.toMatrix'_mulVec] using ht

end Feit.ProjectiveMatrixSemilinearR13
