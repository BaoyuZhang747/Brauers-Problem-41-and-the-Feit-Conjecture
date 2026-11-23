import Feit.CyclicComplexConstituentExtensionR20

/-! Scalar extension of the SAME semilinear return and transport by the SAME
constituent comparison. Compatibility of the two coefficient automorphisms is
explicit; no extension of an arbitrary coefficient automorphism is asserted.

The two tensor constructions below adapt
`IntegralReductionSemilinear.residueSemilinearEquiv` and
`IntegralReductionSemilinear.baseChangeSemilinearEquiv` (in namespace
`Feit.IntegralReduction`) to independent scalar and carrier universes. Their
construction and scalar-linearity proof are retained; the mapped return and
its transport to the specified complex constituent are the additional results. -/

noncomputable section
namespace Feit.CyclicComplexSemilinearReturnR20
open scoped TensorProduct
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Tensor
variable {K L V : Type*} [CommRing K] [CommRing L] [Algebra K L]
  [AddCommGroup V] [Module K V]
  (gamma : K ≃+* K) (sigma : L ≃+* L)
  (hcompat : ∀ c : K, sigma (algebraMap K L c) = algebraMap K L (gamma c))

def scalarEquiv : L ≃ₛₗ[RingHomClass.toRingHom gamma] L where
  __ := sigma.toAddEquiv
  map_smul' c a := by
    change sigma (c • a) = gamma c • sigma a
    simp only [Algebra.smul_def, map_mul, hcompat]

def tensorEquiv (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V) :
    (L ⊗[K] V) ≃ₛₗ[RingHomClass.toRingHom sigma] (L ⊗[K] V) where
  __ := (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S).toAddEquiv
  map_smul' a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
        change sigma (a * b) ⊗ₜ[K] S v = sigma a • (sigma b ⊗ₜ[K] S v)
        simp [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy =>
        change (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) (a • x) =
          sigma a • (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) x at hx
        change (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) (a • y) =
          sigma a • (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) y at hy
        change (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) (a • (x + y)) =
          sigma a • (TensorProduct.congr (scalarEquiv gamma sigma hcompat) S) (x + y)
        rw [smul_add, map_add, map_add, smul_add, hx, hy]

@[simp] theorem tensorEquiv_tmul
    (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V) (a : L) (v : V) :
    tensorEquiv gamma sigma hcompat S (a ⊗ₜ[K] v) = sigma a ⊗ₜ[K] S v := rfl

/-- The same scalar function is mapped through the coefficient embedding. -/
theorem tensor_return {H : Type*} [Monoid H]
    (R : Representation K H V) (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (chi : H → K) (hreturn : ∀ a x, S (R a x) = chi a • R a (S x))
    (a : H) (x : L ⊗[K] V) :
    tensorEquiv gamma sigma hcompat S (IntegralReduction.baseChange (k := L) R a x) =
      algebraMap K L (chi a) • IntegralReduction.baseChange (k := L) R a
        (tensorEquiv gamma sigma hcompat S x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
      change sigma c ⊗ₜ[K] S (R a v) =
        algebraMap K L (chi a) • (sigma c ⊗ₜ[K] R a (S v))
      rw [hreturn, TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul]
  | add x y hx hy =>
      simpa only [map_add, smul_add] using congrArg₂ (· + ·) hx hy
end Tensor

section Complex
variable {K V W : Type*} [Field K] [Algebra K ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  (e : W ≃ₗ[ℂ] (ℂ ⊗[K] V)) (gamma : K ≃+* K) (sigma : ℂ ≃+* ℂ)
  (hcompat : ∀ c : K, sigma (algebraMap K ℂ c) = algebraMap K ℂ (gamma c))
  (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)

def conjugateTensor : W ≃ₛₗ[RingHomClass.toRingHom sigma] W :=
  (e.trans (tensorEquiv gamma sigma hcompat S)).trans e.symm

theorem conjugateTensor_apply (x : W) :
    conjugateTensor e gamma sigma hcompat S x =
      e.symm (tensorEquiv gamma sigma hcompat S (e x)) := rfl

theorem conjugateTensor_tmul (c : ℂ) (v : V) :
    conjugateTensor e gamma sigma hcompat S (e.symm (c ⊗ₜ[K] v)) =
      e.symm (sigma c ⊗ₜ[K] S v) := by
  change e.symm (tensorEquiv gamma sigma hcompat S (e (e.symm (c ⊗ₜ[K] v)))) = _
  rw [e.apply_symm_apply, tensorEquiv_tmul]
end Complex

open CyclicAutomorphismAmbient
variable {K G V W : Type*} [Field K] [Algebra K ℂ] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]

/-- Return for the literal complex extension constructed using the same comparison. -/
theorem extension_return (phi : MulAut G)
    (R : Representation K (Ambient phi) V) (tau : Representation K G V)
    (eta : Representation ℂ G W)
    (e : Representation.Equiv eta (IntegralReduction.baseChange (k := ℂ) tau))
    (gamma : K ≃+* K) (sigma : ℂ ≃+* ℂ)
    (hcompat : ∀ c : K, sigma (algebraMap K ℂ c) = algebraMap K ℂ (gamma c))
    (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V) (chi : Ambient phi → K)
    (hreturn : ∀ a x, S (R a x) = chi a • R a (S x)) (a : Ambient phi) (x : W) :
    conjugateTensor e.toLinearEquiv gamma sigma hcompat S
        (CyclicComplexConstituentExtensionR20.extension phi R tau eta e a x) =
      algebraMap K ℂ (chi a) •
        CyclicComplexConstituentExtensionR20.extension phi R tau eta e a
          (conjugateTensor e.toLinearEquiv gamma sigma hcompat S x) := by
  have h := congrArg e.symm
    (tensor_return gamma sigma hcompat R S chi hreturn a (e x))
  change e.symm (tensorEquiv gamma sigma hcompat S
      (e (e.symm (IntegralReduction.baseChange (k := ℂ) R a (e x))))) =
    algebraMap K ℂ (chi a) • e.symm (IntegralReduction.baseChange (k := ℂ) R a
      (e (e.symm (tensorEquiv gamma sigma hcompat S (e x)))))
  have hleft : e (e.symm (IntegralReduction.baseChange (k := ℂ) R a (e x))) =
      IntegralReduction.baseChange (k := ℂ) R a (e x) := e.right_inv _
  have hright : e (e.symm (tensorEquiv gamma sigma hcompat S (e x))) =
      tensorEquiv gamma sigma hcompat S (e x) := e.right_inv _
  exact (congrArg (fun z => e.symm (tensorEquiv gamma sigma hcompat S z)) hleft).trans
    ((h.trans (e.symm.map_smul _ _)).trans
      (congrArg (fun z => algebraMap K ℂ (chi a) •
        e.symm (IntegralReduction.baseChange (k := ℂ) R a z)) hright.symm))

end Feit.CyclicComplexSemilinearReturnR20
