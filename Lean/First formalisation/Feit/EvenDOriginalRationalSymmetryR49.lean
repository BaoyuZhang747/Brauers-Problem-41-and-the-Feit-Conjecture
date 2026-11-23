import Feit.ImportedLinearAlgebraReflectionR8
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The literal symmetry used in original D6, in characteristic two.
For the SAME nonsingular vector v, construct j_v(x)=x+B(x,v)/Q(v)*v.
The universal quadratic/polar laws prove that it is an involutory
isometry; actual polar covariance and s(v)=v give centralization of the
same s. Its displacement has rank one, hence the precise Dickson-rank
formula gives invariant one. Actual rational v and orthogonal/graph
realizations remain source applications, not silently supplied outcomes. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalRationalSymmetryR49

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

def coefficient (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (v : V) : V →ₗ[K] K :=
  (Q v)⁻¹ • B.flip v

@[simp] theorem coefficient_apply (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (v x : V) : coefficient B Q v x=B x v / Q v := by
  simp only [coefficient,LinearMap.smul_apply,LinearMap.flip_apply,smul_eq_mul,
    div_eq_mul_inv,mul_comm]

def symmetry (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K) (v : V)
    (hvv : B v v=0) : V ≃ₗ[K] V :=
  Module.reflection (f := coefficient B Q v) (x := v)
    (by simp only [coefficient_apply,hvv,zero_div,CharTwo.two_eq_zero])

theorem symmetry_apply (B : V →ₗ[K] V →ₗ[K] K) (Q : V → K)
    (v : V) (hvv : B v v=0) (x : V) :
    symmetry B Q v hvv x=x+coefficient B Q v x • v := by
  simp only [symmetry,Module.reflection_apply,sub_eq_add_neg,← neg_smul,CharTwo.neg_eq]

theorem original_symmetry_involutive (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (v : V) (hvv : B v v=0) :
    Function.Involutive (symmetry B Q v hvv) := by
  exact Module.involutive_reflection _

theorem original_symmetry_isometry (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (v : V) (hvv : B v v=0) (hv : Q v≠0)
    (hquadratic : ∀ (x : V) (c : K),
      Q (x+c • v)=Q x+c^2*Q v+c*B x v) :
    ∀ x, Q (symmetry B Q v hvv x)=Q x := by
  intro x
  let c : K := coefficient B Q v x
  have hc : c*Q v=B x v := by
    change coefficient B Q v x*Q v=B x v
    rw [coefficient_apply,div_mul_cancel₀ _ hv]
  have hc2 : c^2*Q v=c*B x v := by
    calc
      c^2*Q v=c*(c*Q v) := by ring
      _=c*B x v := by rw [hc]
  rw [symmetry_apply,hquadratic]
  change Q x+c^2*Q v+c*B x v=Q x
  rw [hc2,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem original_symmetry_centralizes (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (v : V) (hvv : B v v=0)
    (s : V ≃ₗ[K] V) (hsv : s v=v)
    (hpolar : ∀ x, B (s x) (s v)=B x v) :
    ∀ x, symmetry B Q v hvv (s x)=s (symmetry B Q v hvv x) := by
  intro x
  have hc : coefficient B Q v (s x)=coefficient B Q v x := by
    simp only [coefficient_apply]
    exact congrArg (fun b : K => b / Q v) (by simpa only [hsv] using hpolar x)
  simp only [symmetry_apply,map_add,map_smul,hc,hsv]

theorem original_symmetry_displacement_rank (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (hQ0 : Q 0=0) (v : V) (hvv : B v v=0) (hv : Q v≠0)
    (hnondegenerate : ∃ x, B x v≠0) :
    Module.finrank K (LinearMap.range
      ((symmetry B Q v hvv).toLinearMap-LinearMap.id))=1 := by
  have hv0 : v≠0 := by
    intro h
    exact hv (by simpa only [h] using hQ0)
  have hf : coefficient B Q v≠0 := by
    obtain ⟨x,hx⟩ := hnondegenerate
    intro hz
    have hval := congrArg (fun f : V →ₗ[K] K => f x) hz
    have hzero : B x v / Q v=0 := by simpa only [coefficient_apply,LinearMap.zero_apply] using hval
    exact (div_ne_zero hx hv) hzero
  have heq : (symmetry B Q v hvv).toLinearMap-LinearMap.id=
      (coefficient B Q v).smulRight v := by
    ext x
    simp only [LinearMap.sub_apply,LinearEquiv.coe_coe,symmetry_apply,
      LinearMap.id_apply,LinearMap.smulRight_apply]
    abel
  rw [heq,LinearMap.range_smulRight_apply hf]
  exact finrank_span_singleton hv0

theorem original_symmetry_dickson_one (B : V →ₗ[K] V →ₗ[K] K)
    (Q : V → K) (hQ0 : Q 0=0) (v : V) (hvv : B v v=0) (hv : Q v≠0)
    (hnondegenerate : ∃ x, B x v≠0)
    (hquadratic : ∀ (x : V) (c : K), Q (x+c • v)=Q x+c^2*Q v+c*B x v)
    (dickson : (V ≃ₗ[K] V) → ZMod 2)
    (hrank : ∀ g, (∀ x, Q (g x)=Q x) → dickson g=
      (Module.finrank K (LinearMap.range (g.toLinearMap-LinearMap.id)) : ZMod 2)) :
    dickson (symmetry B Q v hvv)=1 := by
  rw [hrank _ (original_symmetry_isometry B Q v hvv hv hquadratic),
    original_symmetry_displacement_rank B Q hQ0 v hvv hv hnondegenerate]
  rfl

#check symmetry
#check original_symmetry_involutive
#check original_symmetry_isometry
#check original_symmetry_centralizes
#check original_symmetry_displacement_rank
#check original_symmetry_dickson_one
end Feit.EvenDOriginalRationalSymmetryR49
