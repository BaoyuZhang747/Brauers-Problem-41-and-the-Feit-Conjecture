import Feit.ScalarPeriodDifferenceR8
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Algebra.Rat

/-! Actual extension of integer lattice endomorphisms to Q tensor Z X.
The scalar-period and difference-inverse statements concern these literal
extensions; no geometric Frobenius identification is assumed here. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeOperatorsR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]

abbrev RationalSpace := ℚ ⊗[ℤ] X

def integral : X →+ RationalSpace X :=
  (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom

def extension (f : X →+ Y) : RationalSpace X →ₗ[ℚ] RationalSpace Y :=
  f.toIntLinearMap.baseChange ℚ

@[simp] theorem extension_tmul (f : X →+ Y) (q : ℚ) (x : X) :
    extension X Y f (q ⊗ₜ[ℤ] x)=q ⊗ₜ[ℤ] f x := rfl

@[simp] theorem extension_integral (f : X →+ Y) (x : X) :
    extension X Y f (integral X x)=integral Y (f x) := rfl

theorem extension_difference (f : AddMonoid.End X) (x : X) :
    integral X ((f-1) x)=extension X X f (integral X x)-integral X x := by
  change integral X (f x-x)=_
  rw [map_sub,extension_integral]

theorem extension_pow_tmul (f : AddMonoid.End X) (m : ℕ) (q : ℚ) (x : X) :
    ((extension X X f)^m) (q ⊗ₜ[ℤ] x)=q ⊗ₜ[ℤ] ((f^m) x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,pow_succ]
    change ((extension X X f)^m) (extension X X f (q ⊗ₜ[ℤ] x))=
      q ⊗ₜ[ℤ] ((f^m) (f x))
    change ((extension X X f)^m) (q ⊗ₜ[ℤ] f x)=q ⊗ₜ[ℤ] ((f^m) (f x))
    exact ih (f x)

theorem extension_scalar_period (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (h : f^m=c • (1 : AddMonoid.End X)) :
    (extension X X f)^m=(c : ℚ) • (1 : Module.End ℚ (RationalSpace X)) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro q x
  rw [extension_pow_tmul,h]
  change q ⊗ₜ[ℤ] (c • x)=(c : ℚ) • (q ⊗ₜ[ℤ] x)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',TensorProduct.smul_tmul']
  congr 1

def differenceEquiv (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (hc : (c : ℚ)≠1) (h : f^m=c • (1 : AddMonoid.End X)) :
    RationalSpace X ≃ₗ[ℚ] RationalSpace X :=
  ScalarPeriodDifferenceR8.differenceEquiv ℚ (RationalSpace X)
    (extension X X f) m (c : ℚ) hc (extension_scalar_period X f m c h)

theorem differenceEquiv_integral (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (hc : (c : ℚ)≠1) (h : f^m=c • (1 : AddMonoid.End X)) (x : X) :
    differenceEquiv X f m c hc h (integral X x)=integral X ((f-1) x) := by
  change extension X X f (integral X x)-integral X x=_
  exact (extension_difference X f x).symm

theorem inverse_integral_difference (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (hc : (c : ℚ)≠1) (h : f^m=c • (1 : AddMonoid.End X)) (x : X) :
    (differenceEquiv X f m c hc h).symm (integral X ((f-1) x))=integral X x := by
  rw [←differenceEquiv_integral X f m c hc h,LinearEquiv.symm_apply_apply]

end Feit.RationalLatticeOperatorsR8
