import Feit.FiniteFieldMatrixCarrier
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-! Genuine basis coordinates of a conjugate-first sesquilinear form.
Right nondegeneracy proves invertibility of the actual Gram matrix, and
actual form preservation proves the matrix Gram equation. No Hermitian
classification or standardization premise is used here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.HermitianBasisGramR6
open Matrix Module

section Functions
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (σ : K ≃+* K) (H : V → V → K)
  (ha : ∀ x y z,H (x+y) z=H x z+H y z)
  (hs : ∀ c x y,H (c•x) y=σ c*H x y)
  (hb : ∀ x y z,H x (y+z)=H x y+H x z)
  (ht : ∀ c x y,H x (c•y)=c*H x y)

def ofFunction : V →ₛₗ[σ.toRingHom] V →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ σ.toRingHom (RingHom.id K) H ha
    (fun c x y => by
      simpa only [smul_eq_mul,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom]
        using hs c x y) hb
    (fun c x y => by simpa only [smul_eq_mul,RingHom.id_apply] using ht c x y)

@[simp] theorem ofFunction_apply (x y : V) :
    ofFunction σ H ha hs hb ht x y=H x y := rfl
end Functions

section Gram
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] (σ : K ≃+* K) (b : Basis I K V)
  (B : V →ₛₗ[σ.toRingHom] V →ₗ[K] K)

def gram : Matrix I I K := LinearMap.toMatrix₂ b b B

@[simp] theorem gram_apply (i j : I) : gram σ b B i j=B (b i) (b j) :=
  LinearMap.toMatrix₂_apply b b B i j

theorem gram_hermitian (hB : ∀ x y,B y x=σ (B x y)) :
    ((gram σ b B).map σ).transpose=gram σ b B := by
  ext i j
  change σ (gram σ b B j i)=gram σ b B i j
  rw [gram_apply,gram_apply]
  exact (hB (b j) (b i)).symm

theorem gram_isUnit (hB : ∀ y,(∀ x,B x y=0) → y=0) : IsUnit (gram σ b B) := by
  have hz : ∀ y : I → K,(gram σ b B)*ᵥy=0 → y=0 := by
    intro y hy
    have he : b.equivFun.symm y=0 := by
      apply hB
      intro x
      have hh := dotProduct_toMatrix₂_mulVec b b B (b.equivFun x) y
      change (σ ∘ b.equivFun x) ⬝ᵥ (gram σ b B)*ᵥy=
        B (b.equivFun.symm (b.equivFun x)) (b.equivFun.symm y) at hh
      rw [LinearEquiv.symm_apply_apply,hy,dotProduct_zero] at hh
      exact hh.symm
    exact b.equivFun.symm.injective (he.trans (map_zero b.equivFun.symm).symm)
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw [Matrix.mulVec_sub,hxy,sub_self]

def gramUnit (hB : ∀ y,(∀ x,B x y=0) → y=0) : (Matrix I I K)ˣ :=
  (gram_isUnit σ b B hB).unit

theorem gramUnit_val (hB : ∀ y,(∀ x,B x y=0) → y=0) :
    (gramUnit σ b B hB).val=gram σ b B := (gram_isUnit σ b B hB).unit_spec

theorem gramUnit_hermitian (hB : ∀ y,(∀ x,B x y=0) → y=0)
    (hH : ∀ x y,B y x=σ (B x y)) :
    (((gramUnit σ b B hB).val).map σ).transpose=(gramUnit σ b B hB).val := by
  rw [gramUnit_val]
  exact gram_hermitian σ b B hH

theorem pullback_entry (f : V →ₗ[K] V) (i j : I) :
    (((LinearMap.toMatrix b b f).map σ).transpose * gram σ b B *
      LinearMap.toMatrix b b f) i j=B (f (b i)) (f (b j)) := by
  rw [apply_eq_dotProduct_toMatrix₂_mulVec b b B]
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply,Matrix.map_apply,
    LinearMap.toMatrix_apply,LinearMap.toMatrix₂_apply,dotProduct,Matrix.mulVec,
    Function.comp_apply,RingHom.id_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  exact mul_assoc _ _ _

theorem isometry_gram (f : V →ₗ[K] V) (hf : ∀ x y,B (f x) (f y)=B x y) :
    ((LinearMap.toMatrix b b f).map σ).transpose * gram σ b B *
      LinearMap.toMatrix b b f=gram σ b B := by
  ext i j
  rw [pullback_entry,hf,gram_apply]

theorem isometry_gramUnit (hB : ∀ y,(∀ x,B x y=0) → y=0)
    (f : V →ₗ[K] V) (hf : ∀ x y,B (f x) (f y)=B x y) :
    ((LinearMap.toMatrix b b f).map σ).transpose * (gramUnit σ b B hB).val *
      LinearMap.toMatrix b b f=(gramUnit σ b B hB).val := by
  rw [gramUnit_val]
  exact isometry_gram σ b B f hf
end Gram

section Multiplication
variable {K E I : Type*} [Field K] [Field E] [Algebra K E]
  [Fintype I] [DecidableEq I] (σ : K ≃+* K) (b : Basis I K E)
  (B : E →ₛₗ[σ.toRingHom] E →ₗ[K] K)

theorem leftMul_gram (a : E) (ha : ∀ x y,B (a*x) (a*y)=B x y) :
    ((Algebra.leftMulMatrix b a).map σ).transpose * gram σ b B *
      Algebra.leftMulMatrix b a=gram σ b B := by
  rw [Algebra.leftMulMatrix_apply]
  exact isometry_gram σ b B (Algebra.lmul K E a) ha

theorem regular_gramUnit (hB : ∀ y,(∀ x,B x y=0) → y=0)
    (a : Eˣ) (ha : ∀ x y,B ((a:E)*x) ((a:E)*y)=B x y) :
    (((FiniteFieldMatrixCarrier.regular b a).val).map σ).transpose *
      (gramUnit σ b B hB).val * (FiniteFieldMatrixCarrier.regular b a).val=
        (gramUnit σ b B hB).val := by
  rw [gramUnit_val]
  exact leftMul_gram σ b B (a:E) ha
end Multiplication

end Feit.HermitianBasisGramR6
