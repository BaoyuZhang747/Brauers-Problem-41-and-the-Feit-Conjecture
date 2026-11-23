import Feit.NumberFieldPrimeResidue
import Mathlib.Algebra.Ring.GeomSum

/-! Reduction preserves torsion whose order is prime to the residue
characteristic. The proof uses the geometric sum identity; neither Hensel
lifting nor an injectivity assumption on reduction is needed. -/

noncomputable section
namespace Feit.PrimeToResidueTorsion

open Finset
variable {O k : Type*} [CommRing O] [IsDomain O] [Field k]
  (f : O →+* k) {n : ℕ}

theorem eq_one (hn : (n : k) ≠ 0) {x : O} (hx : x ^ n = 1) (hred : f x = 1) :
    x = 1 := by
  have hs : f (∑ i ∈ range n, x ^ i) = (n : k) := by
    simp [map_sum, map_pow, hred]
  have hne : (∑ i ∈ range n, x ^ i) ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hs
    exact hn hs.symm
  have hp := geom_sum_mul x n
  rw [hx, sub_self] at hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hne)

theorem unit_eq_one_iff (hn : (n : k) ≠ 0) {x : Oˣ} (hx : x ^ n = 1) :
    Units.map f.toMonoidHom x = 1 ↔ x = 1 := by
  constructor
  · intro h
    apply Units.ext
    apply eq_one f hn (congrArg (fun u : Oˣ => (u : O)) hx)
    exact congrArg (fun u : kˣ => (u : k)) h
  · rintro rfl
    exact map_one _

theorem unit_orderOf (hn : (n : k) ≠ 0) {x : Oˣ} (hx : x ^ n = 1) :
    orderOf (Units.map f.toMonoidHom x) = orderOf x := by
  apply orderOf_eq_orderOf_iff.mpr
  intro j
  rw [← map_pow]
  exact unit_eq_one_iff f hn (by rw [pow_right_comm, hx, one_pow])

variable {G : Type*} [Group G]

theorem line_eq_one_iff (hn : (n : k) ≠ 0) (ν : G →* Oˣ)
    (hν : ∀ g, ν g ^ n = 1) :
    (Units.map f.toMonoidHom).comp ν = 1 ↔ ν = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    exact (unit_eq_one_iff f hn (hν g)).mp (congrArg (fun μ : G →* kˣ => μ g) h)
  · rintro rfl
    ext g
    exact map_one _

theorem line_orderOf (hn : (n : k) ≠ 0) (ν : G →* Oˣ)
    (hν : ∀ g, ν g ^ n = 1) :
    orderOf ((Units.map f.toMonoidHom).comp ν) = orderOf ν := by
  apply orderOf_eq_orderOf_iff.mpr
  intro j
  have hp : ((Units.map f.toMonoidHom).comp ν) ^ j =
      (Units.map f.toMonoidHom).comp (ν ^ j) := by ext g; simp
  rw [hp]
  exact line_eq_one_iff f hn (ν ^ j) (fun g => by
    change (ν g ^ j) ^ n = 1
    rw [pow_right_comm, hν g, one_pow])

end Feit.PrimeToResidueTorsion
