import Feit.BoundedPermutationOrbitsR3
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact orbit weights in a fixed-point sum. The full SameCycle fiber has
cardinality equal to the actual minimal period, via the genuine cyclic action
orbit and ZMod. This proves, rather than assumes, the orbit-size factors used
when the trivial-dual power transform is grouped by scalar Frobenius orbit. -/

noncomputable section
open scoped BigOperators
namespace Feit.BoundedOrbitFixedPointSumR3
open Function BoundedPermutationOrbitsR3

variable {X : Type*} (φ : Equiv.Perm X)

theorem sameCycle_iff_mem_orbit (x y : X) :
    φ.SameCycle x y ↔ y ∈ MulAction.orbit (Subgroup.zpowers φ) x := by
  constructor
  · rintro ⟨z, hz⟩
    exact MulAction.mem_orbit_iff.mpr ⟨⟨φ ^ z, Subgroup.zpow_mem_zpowers φ z⟩, hz⟩
  · rintro ⟨g, hg⟩
    obtain ⟨z, hz⟩ := g.property
    change g.val x = y at hg
    exact ⟨z, by simpa only [← hz] using hg⟩

def orbitFiberEquiv (o : Orbits φ) :
    {x : X // Quotient.mk _ x = o} ≃ MulAction.orbit (Subgroup.zpowers φ) o.out :=
  Equiv.subtypeEquivRight fun x => by
    rw [← sameCycle_iff_mem_orbit]
    constructor
    · intro hx
      exact Quotient.exact (s := Equiv.Perm.SameCycle.setoid φ)
        ((Quotient.out_eq o).trans hx.symm)
    · intro hx
      exact (Quotient.sound hx).symm.trans (Quotient.out_eq o)

/-- Full quotient-fiber cardinality, not only a chosen finite support.
The statement also handles nonperiodic fibers through Nat.card=0. -/
theorem orbit_fiber_card (o : Orbits φ) :
    Nat.card {x : X // Quotient.mk _ x = o} = orbitDegree φ o := by
  have h := Nat.card_congr ((orbitFiberEquiv φ o).trans (MulAction.orbitZPowersEquiv φ o.out))
  rw [Nat.card_zmod] at h
  have he : minimalPeriod φ o.out = orbitDegree φ o := by
    change orbitDegree φ (Quotient.mk _ o.out) = orbitDegree φ o
    rw [Quotient.out_eq]
  exact h.trans he

abbrev FixedPoints (r : ℕ) := {x : X // IsPeriodicPt φ r x}

def fixedOrbit (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) (x : FixedPoints φ r) :
    BoundedOrbits φ n :=
  ⟨Quotient.mk _ x.val, x.property.minimalPeriod_pos hr,
    (x.property.minimalPeriod_le hr).trans hrn⟩

@[simp] theorem fixedOrbit_val (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : FixedPoints φ r) : (fixedOrbit φ n r hr hrn x).val = Quotient.mk _ x.val := rfl

theorem fixedOrbit_degree_dvd (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x : FixedPoints φ r) : degree φ (fixedOrbit φ n r hr hrn x) ∣ r :=
  x.property.minimalPeriod_dvd

def fixedFiberEquiv (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (o : BoundedOrbits φ n) (ho : degree φ o ∣ r) :
    {x : FixedPoints φ r // fixedOrbit φ n r hr hrn x = o} ≃
      {x : X // Quotient.mk _ x = o.val} where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, by
    apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
    have he : minimalPeriod φ x.val = degree φ o := congrArg (orbitDegree φ) x.property
    exact he.symm ▸ ho⟩, Subtype.ext x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

theorem fixed_fiber_card (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (o : BoundedOrbits φ n) (ho : degree φ o ∣ r) :
    Nat.card {x : FixedPoints φ r // fixedOrbit φ n r hr hrn x = o} = degree φ o :=
  (Nat.card_congr (fixedFiberEquiv φ n r hr hrn o ho)).trans (orbit_fiber_card φ o.val)

/-- Grouping an actual fixed-point sum gives exactly degree(o) copies on
orbits whose degree divides r, and zero on the other bounded orbits. -/
theorem sum_fixed_by_orbits (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    [Fintype (FixedPoints φ r)] [Fintype (BoundedOrbits φ n)]
    {A : Type*} [AddCommMonoid A] (f : BoundedOrbits φ n → A) :
    (∑ x : FixedPoints φ r, f (fixedOrbit φ n r hr hrn x)) =
      ∑ o : BoundedOrbits φ n, if degree φ o ∣ r then degree φ o • f o else 0 := by
  classical
  rw [← Fintype.sum_fiberwise' (fixedOrbit φ n r hr hrn) f]
  apply Finset.sum_congr rfl
  intro o _
  by_cases ho : degree φ o ∣ r
  · rw [if_pos ho, Finset.sum_const, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card, fixed_fiber_card φ n r hr hrn o ho]
  · rw [if_neg ho]
    have hn : IsEmpty {x : FixedPoints φ r // fixedOrbit φ n r hr hrn x = o} :=
      ⟨fun x => ho (x.property ▸ fixedOrbit_degree_dvd φ n r hr hrn x.val)⟩
    exact Finset.sum_eq_zero fun x _ => isEmptyElim x

end Feit.BoundedOrbitFixedPointSumR3
