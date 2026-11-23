import Feit.RationalLatticeSourcePointsR8
import Mathlib.Algebra.Order.Ring.Abs

/-! Injectivity of the constructed SAME-psi points for a perfect integral
pairing. The proof uses the literal signed numerator and scalar period.
It adds no geometric recognition, surjectivity or published input. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.RationalLatticeSourceInjectivityR9
open RationalLatticeDenominatorR8 RationalLatticeSourcePointsR8
variable (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]

/-- Divisibility against the entire integer dual detects divisibility in X. -/
theorem integral_divisibility (p : X →+ Y →+ ℤ) (hp : Function.Bijective p)
    (d : ℤ) (hd : d ≠ 0) (x : X) (h : ∀ y, d ∣ p x y) :
    ∃ z : X, x = d • z := by
  let a : Y → ℤ := fun y => Classical.choose (h y)
  have ha (y : Y) : p x y = d * a y := Classical.choose_spec (h y)
  let v : Y →+ ℤ :=
    { toFun := a
      map_zero' := by
        apply mul_left_cancel₀ hd
        rw [←ha, map_zero, mul_zero]
      map_add' := by
        intro y z
        apply mul_left_cancel₀ hd
        rw [←ha, map_add, ha y, ha z, mul_add] }
  obtain ⟨z, hz⟩ := hp.2 v
  refine ⟨z, hp.1 ?_⟩
  ext y
  change p x y = (p (d • z)) y
  rw [map_zsmul, hz]
  exact ha y

theorem integral_cancel (p : X →+ Y →+ ℤ) (hp : Function.Injective p)
    (d : ℤ) (hd : d ≠ 0) {x z : X} (h : d • x = d • z) : x = z := by
  apply hp
  ext y
  apply mul_left_cancel₀ hd
  have he := congrArg (fun a : X => p a y) h
  simpa only [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id] using he

theorem difference_numerator (f : AddMonoid.End X) (m : ℕ) (c : ℤ)
    (hperiod : f^m = c • (1 : AddMonoid.End X)) (x : X) :
    (f-1 : AddMonoid.End X) (numerator X f m x) = (c-1) • x := by
  have he : (f-1)*(∑ i ∈ Finset.range m, f^i) =
      (c-1) • (1 : AddMonoid.End X) := by
    rw [mul_geom_sum, hperiod, sub_smul, one_smul]
  have h := congrArg (fun T : AddMonoid.End X => T x) he
  change (f-1 : AddMonoid.End X) ((∑ i ∈ Finset.range m, f^i) x) = (c-1) • x at h
  let ev : AddMonoid.End X →+ X :=
    { toFun := fun T => T x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum : (∑ i ∈ Finset.range m, f^i) x = numerator X f m x :=
    map_sum ev _ _
  rwa [hsum] at h

theorem root_zpow_eq_one_iff (d a : ℤ) (hd : d ≠ 0) :
    SignedComplexRootsR4.root d ^ a = 1 ↔ d ∣ a := by
  rw [(SignedComplexRootsR4.primitive d hd).zpow_eq_one_iff_dvd,
    Int.natCast_natAbs, abs_dvd]

variable (p : X →+ Y →+ ℤ) (hp : Function.Bijective p)
  (f : AddMonoid.End X) (g : AddMonoid.End Y)
  (m : ℕ) (c : ℤ) (hc : (c : ℚ) ≠ 1)
  (hperiod : f^m = c • (1 : AddMonoid.End X))
  (hadj : ∀ x y, p (f x) y = p x (g y))
  (L : Type*) [Field L] (ell : ℕ)
  (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (hcop : (c-1).natAbs.Coprime ell)

include hp in
theorem points_eq_zero (x : X ⧸ (f-1).range)
    (hx : points X Y p f g m c hc hperiod hadj L ell psi hcop x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (f-1).range x
  have hd : c-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc)
  have hdiv (y : Y) : c-1 ∣ p (numerator X f m a) y := by
    apply (root_zpow_eq_one_iff (c-1) _ hd).mp
    rw [←points_mk_psi X Y p f g m c hc hperiod hadj L ell psi hcop a y, hx]
    change (psi 1).val = 1
    rw [map_one]
    rfl
  obtain ⟨z, hz⟩ := integral_divisibility X Y p hp (c-1) hd _ hdiv
  have he : (c-1) • ((f-1 : AddMonoid.End X) z) = (c-1) • a := by
    rw [←map_zsmul, ←hz]
    exact difference_numerator X f m c hperiod a
  have hz' : (f-1 : AddMonoid.End X) z = a := integral_cancel X Y p hp.1 _ hd he
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨z, hz'⟩

include hp in
theorem points_injective :
    Function.Injective (points X Y p f g m c hc hperiod hadj L ell psi hcop) := by
  intro x z hxz
  apply sub_eq_zero.mp
  apply points_eq_zero X Y p hp f g m c hc hperiod hadj L ell psi hcop
  rw [map_sub, hxz, sub_self]

end Feit.RationalLatticeSourceInjectivityR9
