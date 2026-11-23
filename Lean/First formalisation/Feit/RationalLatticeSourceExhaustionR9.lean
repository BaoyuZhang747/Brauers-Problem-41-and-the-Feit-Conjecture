import Feit.RationalLatticeSourceInjectivityR9
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Integral logarithms of fixed characters produce actual source cokernel
classes. This algebraic step retains the SAME source convention and signed
denominator; the logarithm existence is proved in concrete lattice consumers. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeSourceExhaustionR9
open RationalLatticeDenominatorR8 RationalLatticeSourcePointsR8
open RationalLatticeSourceInjectivityR9
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]

theorem numerator_as_end (f : AddMonoid.End X) (m : ℕ) (x : X) :
    numerator X f m x = (∑i ∈ Finset.range m,f^i) x := by
  let ev : AddMonoid.End X →+ X :=
    { toFun := fun T=>T x
      map_zero' := rfl
      map_add' := fun _ _=>rfl }
  exact (map_sum ev (fun i=>f^i) (Finset.range m)).symm

theorem numerator_difference (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (hperiod : f^m=c • (1 : AddMonoid.End X)) (x : X) :
    numerator X f m ((f-1) x)=(c-1) • x := by
  have he : (∑i ∈ Finset.range m,f^i)*(f-1)=
      (c-1) • (1 : AddMonoid.End X) := by
    rw [geom_sum_mul,hperiod,sub_smul,one_smul]
  rw [numerator_as_end]
  exact congrArg (fun T : AddMonoid.End X=>T x) he

theorem numerator_zsmul (f : AddMonoid.End X) (m : ℕ) (d : ℤ) (x : X) :
    numerator X f m (d • x)=d • numerator X f m x := by
  rw [numerator_as_end,numerator_as_end,map_zsmul]

variable (p : X →+ Y →+ ℤ) (hp : Function.Bijective p)
  (f : AddMonoid.End X) (g : AddMonoid.End Y)
  (m : ℕ) (c : ℤ) (hc : (c : ℚ)≠1)
  (hperiod : f^m=c • (1 : AddMonoid.End X))
  (hadj : ∀x y,p (f x) y=p x (g y))
  (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell)

include hp in
/-- A logarithm of a fixed character yields a class in the literal cokernel. -/
theorem exists_point_of_logarithm (chi : Y →+ Additive Lˣ)
    (hfix : ∀y,chi (g y)=chi y) (a : X)
    (hlog : ∀y,(psi (Additive.toMul (chi y))).val=
      SignedComplexRootsR4.root (c-1)^(p a y)) :
    ∃x,points X Y p f g m c hc hperiod hadj L ell psi hcop x=chi := by
  have hd : c-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hc)
  have hdiv (y : Y) : c-1 ∣ p ((f-1) a) y := by
    apply (root_zpow_eq_one_iff (c-1) _ hd).mp
    have hp' : p ((f-1) a) y=p a ((g-1) y) := by
      change p (f a-a) y=p a (g y-y)
      simp only [map_sub,AddMonoidHom.sub_apply,hadj]
    have hz : chi ((g-1) y)=0 := by
      change chi (g y-y)=0
      rw [map_sub,hfix,sub_self]
    rw [hp',←hlog,hz]
    change (psi 1).val=1
    rw [map_one]
    rfl
  obtain ⟨z,hz⟩ := integral_divisibility X Y p hp (c-1) hd ((f-1) a) hdiv
  have hn : numerator X f m z=a := by
    apply integral_cancel X Y p hp.1 (c-1) hd
    rw [←numerator_zsmul,←hz,numerator_difference X f m c hperiod]
  refine ⟨QuotientAddGroup.mk' (f-1).range z,?_⟩
  apply AddMonoidHom.ext
  intro y
  apply Additive.toMul.injective
  apply psi.injective
  apply Subtype.ext
  rw [points_mk_psi,hn,hlog]

end Feit.RationalLatticeSourceExhaustionR9
