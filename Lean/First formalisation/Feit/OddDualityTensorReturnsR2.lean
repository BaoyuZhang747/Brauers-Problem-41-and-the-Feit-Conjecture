import Feit.OddDualityTensorMatricesR2

/-! The literal ratio of coefficient returns and centralizer scalars on the
source tensor X tensor dual Y. The finite reindexing changes no coefficient
or scalar, and no return of the tensor is assumed. -/

noncomputable section
open scoped Kronecker
namespace Feit.OddDualityTensorReturnsR2
open ProjectiveMatrixDuality OddDualityFiberGeometryR2 OddDualityTensorMatricesR2

variable {K : Type} [Field K] {r s : ℕ}

def kroneckerHom :
    ((Matrix (Fin r) (Fin r) K)ˣ × (Matrix (Fin s) (Fin s) K)ˣ) →*
      (Matrix (Fin r × Fin s) (Fin r × Fin s) K)ˣ where
  toFun p := ProjectiveTensor.kroneckerUnit p.1 p.2
  map_one' := by apply Units.ext; exact Matrix.one_kronecker_one
  map_mul' p q := by
    apply Units.ext
    exact Matrix.mul_kronecker_mul _ _ _ _

theorem kroneckerHom_scalar (e f : Kˣ) :
    kroneckerHom (scalar (ι := Fin r) e, scalar (ι := Fin s) f) = scalar (e * f) := by
  apply Units.ext
  change (scalar (ι := Fin r) e : Matrix (Fin r) (Fin r) K) ⊗ₖ
    (scalar (ι := Fin s) f : Matrix (Fin s) (Fin s) K) =
      (scalar (ι := Fin r × Fin s) (e * f) : Matrix (Fin r × Fin s) (Fin r × Fin s) K)
  rw [scalar_coe, scalar_coe, scalar_coe]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
  rfl

theorem kroneckerHom_coefficient (σ : K ≃+* K)
    (X : (Matrix (Fin r) (Fin r) K)ˣ) (Y : (Matrix (Fin s) (Fin s) K)ˣ) :
    coefficient σ (kroneckerHom (X, Y)) = kroneckerHom (coefficient σ X, coefficient σ Y) := by
  apply Units.ext
  ext i j
  exact map_mul σ _ _

def reindexHom : (Matrix (Fin r × Fin s) (Fin r × Fin s) K)ˣ →*
    (Matrix (Fin (r * s)) (Fin (r * s)) K)ˣ :=
  Units.map (Matrix.reindexAlgEquiv K K finProdFinEquiv).toMonoidHom

theorem reindexHom_scalar (e : Kˣ) : reindexHom (r := r) (s := s) (scalar e) = scalar e := by
  apply Units.ext
  change Matrix.reindexAlgEquiv K K finProdFinEquiv
    (scalar (ι := Fin r × Fin s) e : Matrix (Fin r × Fin s) (Fin r × Fin s) K) =
      (scalar (ι := Fin (r * s)) e : Matrix (Fin (r * s)) (Fin (r * s)) K)
  rw [scalar_coe, scalar_coe, map_smul, map_one]

theorem reindexHom_coefficient (σ : K ≃+* K)
    (X : (Matrix (Fin r × Fin s) (Fin r × Fin s) K)ˣ) :
    coefficient σ (reindexHom X) = reindexHom (coefficient σ X) := by
  apply Units.ext
  rfl

def tensorUnit (X : (Matrix (Fin r) (Fin r) K)ˣ)
    (Y : (Matrix (Fin s) (Fin s) K)ˣ) :
    (Matrix (Fin (r * s)) (Fin (r * s)) K)ˣ := reindexHom (kroneckerHom (X, dual Y))

theorem tensorUnit_scalar (e f : Kˣ) :
    tensorUnit (scalar (ι := Fin r) e) (scalar (ι := Fin s) f) = scalar (e / f) := by
  rw [tensorUnit, dual_scalar, kroneckerHom_scalar, reindexHom_scalar, div_eq_mul_inv]

theorem tensorUnit_return (σ : K ≃+* K)
    (X S : (Matrix (Fin r) (Fin r) K)ˣ)
    (Y T : (Matrix (Fin s) (Fin s) K)ˣ) (e f : Kˣ)
    (hX : coefficient σ X = scalar e * MulAut.conj S X)
    (hY : coefficient σ Y = scalar f * MulAut.conj T Y) :
    coefficient σ (tensorUnit X Y) =
      scalar (e / f) * MulAut.conj (tensorUnit S T) (tensorUnit X Y) := by
  rw [tensorUnit, reindexHom_coefficient, kroneckerHom_coefficient,
    coefficient_dual, hX, hY, map_mul dual, dual_scalar, dual_conj]
  have hp :
      (scalar e * MulAut.conj S X, scalar f⁻¹ * MulAut.conj (dual T) (dual Y)) =
        (scalar e, scalar f⁻¹) *
          ((S, dual T) * (X, dual Y) * (S, dual T)⁻¹) := rfl
  rw [hp, map_mul kroneckerHom, kroneckerHom_scalar,
    map_mul kroneckerHom, map_mul kroneckerHom, map_inv kroneckerHom,
    map_mul reindexHom, reindexHom_scalar,
    map_mul reindexHom, map_mul reindexHom, map_inv reindexHom]
  rfl

variable {A : Type} [Group A] (N H : Subgroup A) [N.Normal]
  (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
  (Y : H → (Matrix (Fin s) (Fin s) K)ˣ)

theorem tensor_eq_tensorUnit (g : Ambient N H) :
    tensor N H X Y g = tensorUnit (X g.val.1) (Y g.val.2) := rfl

theorem tensor_return (σ : K ≃+* K) (u v : A ⧸ N → Kˣ)
    (S : (Matrix (Fin r) (Fin r) K)ˣ) (T : (Matrix (Fin s) (Fin s) K)ˣ)
    (hX : ∀ a, coefficient σ (X a) = scalar (u (QuotientGroup.mk' N a)) * MulAut.conj S (X a))
    (hY : ∀ a : H, coefficient σ (Y a) =
      scalar (v (QuotientGroup.mk' N a.val)) * MulAut.conj T (Y a))
    (g : Ambient N H) :
    coefficient σ (tensor N H X Y g) =
      scalar (u (projection N H g) / v (projection N H g)) *
        MulAut.conj (tensorUnit S T) (tensor N H X Y g) := by
  rw [tensor_eq_tensorUnit]
  have hg : QuotientGroup.mk' N g.val.1 = QuotientGroup.mk' N g.val.2.val := g.property
  change _ = scalar (u (QuotientGroup.mk' N g.val.1) / v (QuotientGroup.mk' N g.val.1)) * _
  simpa only [hg] using tensorUnit_return σ (X g.val.1) S (Y g.val.2) T
    (u (QuotientGroup.mk' N g.val.1)) (v (QuotientGroup.mk' N g.val.2.val))
    (hX g.val.1) (hY g.val.2)

theorem tensor_scalar (g : Ambient N H) (e f : Kˣ)
    (hX : X g.val.1 = scalar e) (hY : Y g.val.2 = scalar f) :
    tensor N H X Y g = scalar (e / f) := by
  rw [tensor_eq_tensorUnit, hX, hY, tensorUnit_scalar]

end Feit.OddDualityTensorReturnsR2
