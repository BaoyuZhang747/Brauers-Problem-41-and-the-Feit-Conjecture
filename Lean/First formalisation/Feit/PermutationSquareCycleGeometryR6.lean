import Feit.PermutationSquareOrbitEquivR6

/-! Literal cycle sets and all fibers of the square-orbit fold. The odd case
is the same set of points; the even case is a disjoint union of the cycles
represented by x and f x, with the proved half periods. -/

noncomputable section
open scoped Classical
namespace Feit.PermutationSquareCycleGeometryR6
open Function BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3
open PermutationSquareOrbitsR6

variable {X : Type*} (f : Equiv.Perm X)

theorem sameCycle_iff_square_union (x y : X) :
    f.SameCycle x y ↔ (f^2).SameCycle x y ∨ (f^2).SameCycle (f x) y := by
  constructor
  · exact square_sameCycle_cases f x y
  · rintro (h|h)
    · exact h.of_pow
    · exact h.of_pow.of_apply_left

theorem odd_cycle_same_points (x y : X) (hodd : Odd (minimalPeriod f x)) :
    f.SameCycle x y ↔ (f^2).SameCycle x y := by
  rw [sameCycle_iff_square_union]
  constructor
  · rintro (h|h)
    · exact h
    · exact ((adjacent_sameCycle_iff_odd f x).mpr hodd).trans h
  · exact Or.inl

theorem even_square_cycles_disjoint (x : X) (heven : Even (minimalPeriod f x)) :
    Disjoint {y : X | (f^2).SameCycle x y} {y : X | (f^2).SameCycle (f x) y} := by
  rw [Set.disjoint_left]
  intro y hy hz
  have hodd := (adjacent_sameCycle_iff_odd f x).mp (hy.trans hz.symm)
  exact (Nat.not_odd_iff_even.mpr heven) hodd

def cyclePointEquiv (x : X) : {y : X // f.SameCycle x y} ≃
    {y : X // (Quotient.mk _ y : Orbits f)=Quotient.mk _ x} :=
  Equiv.subtypeEquivRight (fun y => by
    constructor
    · intro h; exact Quotient.sound h.symm
    · intro h; exact (Quotient.exact h).symm)

theorem cycle_card (x : X) : Nat.card {y : X // f.SameCycle x y}=minimalPeriod f x := by
  rw [Nat.card_congr (cyclePointEquiv f x)]
  exact orbit_fiber_card f (Quotient.mk _ x)

theorem square_cycle_card_odd (x : X) (hodd : Odd (minimalPeriod f x)) :
    Nat.card {y : X // (f^2).SameCycle x y}=minimalPeriod f x := by
  rw [cycle_card,square_period_odd f x hodd]

theorem square_cycle_card_even (x : X) (heven : Even (minimalPeriod f x)) :
    Nat.card {y : X // (f^2).SameCycle x y}=minimalPeriod f x/2 ∧
      Nat.card {y : X // (f^2).SameCycle (f x) y}=minimalPeriod f x/2 := by
  have hp : minimalPeriod f (f x)=minimalPeriod f x :=
    (minimalPeriod_sameCycle f x (f x)
      ((Equiv.Perm.SameCycle.rfl : f.SameCycle x x).apply_right)).symm
  constructor
  · rw [cycle_card,square_period_even f x heven]
  · rw [cycle_card,square_period_even f (f x) (hp.symm ▸ heven),hp]

theorem odd_fiber_card (o : Orbits f) (hodd : Odd (orbitDegree f o)) :
    Nat.card {q : Orbits (f^2) // fold f q=o}=1 := by
  induction o using Quotient.inductionOn with
  | h x => exact fiber_card_odd f x hodd

theorem even_fiber_card (o : Orbits f) (heven : Even (orbitDegree f o)) :
    Nat.card {q : Orbits (f^2) // fold f q=o}=2 := by
  induction o using Quotient.inductionOn with
  | h x => exact fiber_card_even f x heven

theorem odd_fiber_degree (o : Orbits f) (hodd : Odd (orbitDegree f o))
    (q : Orbits (f^2)) (hq : fold f q=o) : orbitDegree (f^2) q=orbitDegree f o := by
  rw [orbit_degree,hq,(Nat.coprime_two_right.mpr hodd).gcd_eq_one,Nat.div_one]

theorem even_fiber_degree (o : Orbits f) (heven : Even (orbitDegree f o))
    (q : Orbits (f^2)) (hq : fold f q=o) : orbitDegree (f^2) q=orbitDegree f o/2 := by
  rw [orbit_degree,hq,Nat.gcd_eq_right heven.two_dvd]

end Feit.PermutationSquareCycleGeometryR6
