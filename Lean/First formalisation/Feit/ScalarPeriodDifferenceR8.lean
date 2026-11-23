import Feit.CyclicLatticeNaturalityR8
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.GeomSum

/-! A scalar period constructs the rational difference inverse by a finite
geometric series. In torus applications this is used on the rationalized
lattice only. No integral forward map is inverted. -/
noncomputable section
open scoped BigOperators
namespace Feit.ScalarPeriodDifferenceR8

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]
variable (T : Module.End K M) (m : ℕ) (c : K)

def inverseMap : Module.End K M := (c-1)⁻¹ • ∑ i ∈ Finset.range m,T^i

variable (hc : c≠1) (hperiod : T^m=c • (1 : Module.End K M))

include hc hperiod in
theorem inverse_mul : inverseMap K M T m c*(T-1)=1 := by
  rw [inverseMap,smul_mul_assoc,geom_sum_mul,hperiod]
  have hs : c • (1 : Module.End K M)-1=(c-1) • (1 : Module.End K M) := by
    rw [sub_smul,one_smul]
  rw [hs,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hc),one_smul]

include hc hperiod in
theorem mul_inverse : (T-1)*inverseMap K M T m c=1 := by
  rw [inverseMap,mul_smul_comm,mul_geom_sum,hperiod]
  have hs : c • (1 : Module.End K M)-1=(c-1) • (1 : Module.End K M) := by
    rw [sub_smul,one_smul]
  rw [hs,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hc),one_smul]

def differenceEquiv : M ≃ₗ[K] M :=
  { (T-1 : Module.End K M) with
    invFun := inverseMap K M T m c
    left_inv := by
      intro x
      exact congrArg (fun f : Module.End K M=>f x) (inverse_mul K M T m c hc hperiod)
    right_inv := by
      intro x
      exact congrArg (fun f : Module.End K M=>f x) (mul_inverse K M T m c hc hperiod) }

theorem differenceEquiv_apply (x : M) : differenceEquiv K M T m c hc hperiod x=T x-x := rfl

theorem differenceEquiv_symm_apply (x : M) :
    (differenceEquiv K M T m c hc hperiod).symm x=inverseMap K M T m c x := rfl

variable (N : Type*) [AddCommGroup N] [Module K N]
variable (S : Module.End K N) (n : ℕ) (d : K)
  (hd : d≠1) (hperiodS : S^n=d • (1 : Module.End K N))
  (f : M →ₗ[K] N) (hcomm : ∀x,f (T x)=S (f x))

include hcomm in
theorem inverse_natural (x : M) :
    f ((differenceEquiv K M T m c hc hperiod).symm x)=
      (differenceEquiv K N S n d hd hperiodS).symm (f x) := by
  apply (differenceEquiv K N S n d hd hperiodS).injective
  rw [LinearEquiv.apply_symm_apply,differenceEquiv_apply,←hcomm,←map_sub]
  change f (differenceEquiv K M T m c hc hperiod
    ((differenceEquiv K M T m c hc hperiod).symm x))=f x
  rw [LinearEquiv.apply_symm_apply]

end Feit.ScalarPeriodDifferenceR8
