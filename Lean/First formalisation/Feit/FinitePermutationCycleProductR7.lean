import Feit.BoundedOrbitFixedPointSumR3

/-! Literal minimal-cycle coordinates for a finite permutation and their
product formula. Every original point occurs once; no cycle enumeration
or product decomposition is supplied as a hypothesis. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePermutationCycleProductR7
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3

variable (I : Type*) [Fintype I] (v : Equiv.Perm I)

local instance orbitFintype : Fintype (Orbits v) := Fintype.ofFinite _

def orbitFinMap (o : Orbits v) :
    Fin (minimalPeriod v o.out) → {x : I // Quotient.mk _ x = o} := fun j =>
  ⟨v^[j.val] o.out, by
    have hs : v.SameCycle o.out (v^[j.val] o.out) :=
      (Equiv.Perm.SameCycle.rfl (f := v) (x := o.out)).pow_right (n := j.val)
    exact (Quotient.sound hs).symm.trans (Quotient.out_eq o)⟩

theorem orbitFinMap_injective (o : Orbits v) : Function.Injective (orbitFinMap I v o) := by
  intro i j he
  apply Fin.ext
  exact iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val he)

def orbitFinEquiv (o : Orbits v) :
    Fin (minimalPeriod v o.out) ≃ {x : I // Quotient.mk _ x = o} :=
  Equiv.ofBijective (orbitFinMap I v o)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨orbitFinMap_injective I v o, by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orbit_fiber_card]
        change orbitDegree v (Quotient.mk _ o.out) = orbitDegree v o
        rw [Quotient.out_eq]⟩)

theorem minimalPeriod_pos (o : Orbits v) : 0 < minimalPeriod v o.out := by
  have hp : IsPeriodicPt v (orderOf v) o.out := by
    change (v ^ orderOf v) o.out = o.out
    rw [pow_orderOf_eq_one]
    rfl
  exact hp.minimalPeriod_pos (orderOf_pos _)

theorem prod_fiber (T : Type*) [CommMonoid T] (f : I → T) (o : Orbits v) :
    (∏ x : {x : I // Quotient.mk _ x = o}, f x.val) =
      ∏ j ∈ Finset.range (minimalPeriod v o.out), f (v^[j] o.out) := by
  calc
    _ = ∏ j : Fin (minimalPeriod v o.out), f (v^[j.val] o.out) :=
      (Fintype.prod_equiv (orbitFinEquiv I v o) _ _ (fun _ => rfl)).symm
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => f (v^[j] o.out))
      (minimalPeriod v o.out)

theorem prod_cycles (T : Type*) [CommMonoid T] (f : I → T) :
    (∏ o : Orbits v, ∏ j ∈ Finset.range (minimalPeriod v o.out),
      f (v^[j] o.out)) = ∏ i, f i := by
  simp_rw [← prod_fiber I v T f]
  exact Fintype.prod_fiberwise (fun i : I => (Quotient.mk _ i : Orbits v)) f

end Feit.FinitePermutationCycleProductR7
