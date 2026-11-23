import Feit.CyclotomicIntersectionDegree
import Feit.CyclotomicTwoThreeLayerBounds

/-! Transfer the actual global relative degree in `exc:e7-two-prime-carrier`
to the primary intersections, then apply the proved cyclic primary bounds.
No primary intersection degree is assumed. These are intersection bounds;
the subsequent ramification/separation step is deliberately not asserted. -/

noncomputable section
namespace Feit.CyclotomicGlobalPrimaryBounds
open CyclotomicIntersectionDegree CyclotomicTwoThreeLayerBounds

theorem two_intersection_base (d u : ℕ) (hu : 0 < u) (hodd : Odd u) :
    cyclotomicField (2 ^ (d + 3)) ⊓ cyclotomicField (8 * u) =
      cyclotomicField 8 := by
  rw [cyclotomicField_inf (by positivity) (by positivity)]
  have hcop : Nat.Coprime (2 ^ d) u := hodd.coprime_two_left.pow_left d
  rw [show 2 ^ (d + 3) = 8 * 2 ^ d by rw [pow_add]; ring,
    Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

theorem three_intersection_base (d u : ℕ) (hu : 0 < u) (hcop : Nat.Coprime 3 u) :
    cyclotomicField (3 ^ (d + 1)) ⊓ cyclotomicField (3 * u) =
      cyclotomicField 3 := by
  rw [cyclotomicField_inf (by positivity) (by positivity), pow_succ',
    Nat.gcd_mul_left, (hcop.pow_left d).gcd_eq_one, mul_one]

theorem two_intersection_degree_dvd (d u : ℕ) (hu : 0 < u) (hodd : Odd u)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField (8 * u) ≤ F) :
    (cyclotomicField 8).relfinrank (cyclotomicField (2 ^ (d + 3)) ⊓ F) ∣
      (cyclotomicField (8 * u)).relfinrank F := by
  letI : NeZero (8 * u) := ⟨by positivity⟩
  have h := intersection_relative_degree_dvd
    (cyclotomicField (2 ^ (d + 3))) (cyclotomicField (8 * u)) F hbase
  rwa [two_intersection_base d u hu hodd] at h

theorem three_intersection_degree_dvd (d u : ℕ) (hu : 0 < u)
    (hcop : Nat.Coprime 3 u) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (3 * u) ≤ F) :
    (cyclotomicField 3).relfinrank (cyclotomicField (3 ^ (d + 1)) ⊓ F) ∣
      (cyclotomicField (3 * u)).relfinrank F := by
  letI : NeZero (3 * u) := ⟨by positivity⟩
  have h := intersection_relative_degree_dvd
    (cyclotomicField (3 ^ (d + 1))) (cyclotomicField (3 * u)) F hbase
  rwa [three_intersection_base d u hu hcop] at h

theorem two_intersection_containment (a b d u : ℕ) (hu : 0 < u) (hodd : Odd u)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField (8 * u) ≤ F)
    (hdegree : (cyclotomicField (8 * u)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    cyclotomicField (2 ^ (d + 3)) ⊓ F ≤ cyclotomicField (2 ^ (a + 3)) := by
  apply two_layer_containment a b d
  · exact le_inf (cyclotomicField_le_of_dvd (CyclotomicPrimaryLayerCyclicity.two_base_dvd d))
      ((cyclotomicField_le_of_dvd (dvd_mul_right 8 u)).trans hbase)
  · exact inf_le_left
  · exact (two_intersection_degree_dvd d u hu hodd hbase).trans hdegree

theorem three_intersection_containment (a b d u : ℕ) (hu : 0 < u)
    (hcop : Nat.Coprime 3 u) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (3 * u) ≤ F)
    (hdegree : (cyclotomicField (3 * u)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    cyclotomicField (3 ^ (d + 1)) ⊓ F ≤ cyclotomicField (3 ^ (b + 1)) := by
  apply three_layer_containment a b d
  · exact le_inf (cyclotomicField_le_of_dvd (CyclotomicPrimaryLayerCyclicity.three_base_dvd d))
      ((cyclotomicField_le_of_dvd (dvd_mul_right 3 u)).trans hbase)
  · exact inf_le_left
  · exact (three_intersection_degree_dvd d u hu hcop hbase).trans hdegree

/-- The exact base 24p used in the p≥5 source case. -/
theorem carrier_primary_intersections {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b d e : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    cyclotomicField (2 ^ (d + 3)) ⊓ F ≤ cyclotomicField (2 ^ (a + 3)) ∧
    cyclotomicField (3 ^ (e + 1)) ⊓ F ≤ cyclotomicField (3 ^ (b + 1)) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3p : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr (by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega)
  constructor
  · apply two_intersection_containment a b d (3 * p) (by positivity)
      ((by decide : Odd 3).mul hpodd)
    · simpa only [← mul_assoc, Nat.reduceMul] using hbase
    · simpa only [← mul_assoc, Nat.reduceMul] using hdegree
  · apply three_intersection_containment a b e (8 * p) (by positivity)
      ((by decide : Nat.Coprime 3 8).mul_right h3p)
    · simpa only [← mul_assoc, Nat.reduceMul] using hbase
    · simpa only [← mul_assoc, Nat.reduceMul] using hdegree

/-- The source's p=3 case has base 24. -/
theorem carrier_three_primary_intersections (a b d e : ℕ)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField 24 ≤ F)
    (hdegree : (cyclotomicField 24).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    cyclotomicField (2 ^ (d + 3)) ⊓ F ≤ cyclotomicField (2 ^ (a + 3)) ∧
    cyclotomicField (3 ^ (e + 1)) ⊓ F ≤ cyclotomicField (3 ^ (b + 1)) := by
  exact ⟨two_intersection_containment a b d 3 (by decide) (by decide) hbase hdegree,
    three_intersection_containment a b e 8 (by decide) (by decide) hbase hdegree⟩

end Feit.CyclotomicGlobalPrimaryBounds
