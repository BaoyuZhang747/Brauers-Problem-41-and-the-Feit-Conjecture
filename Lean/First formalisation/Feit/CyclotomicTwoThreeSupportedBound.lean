import Feit.CyclotomicGlobalPrimaryBounds
import Feit.RelativePrimarySeparation

/-! The complete conductor deduction for the source's base24 case once an
actual 2,3-supported cyclotomic ambient is given. Its exponents are arbitrary;
the smaller conductor bound is derived from the original relative degree.
The ramification-to-supported-ambient passage remains a separate theorem. -/

noncomputable section
namespace Feit.CyclotomicTwoThreeSupportedBound
open CyclotomicIntersectionDegree CyclotomicGlobalPrimaryBounds
open CyclotomicTwoThreeLayerBounds

theorem primary_sup (d e : ℕ) :
    cyclotomicField (2 ^ (d + 3)) ⊔ cyclotomicField (3 ^ (e + 1)) =
      cyclotomicField (2 ^ (d + 3) * 3 ^ (e + 1)) := by
  rw [cyclotomicField_sup (by positivity) (by positivity),
    (((by decide : Nat.Coprime 2 3).pow_left (d + 3)).pow_right (e + 1)).lcm_eq_mul]

theorem base_le_sup (d e : ℕ) :
    cyclotomicField 24 ≤ cyclotomicField (2 ^ (d + 3)) ⊔ cyclotomicField (3 ^ (e + 1)) := by
  rw [primary_sup]
  exact cyclotomicField_le_of_dvd
    (show 24 ∣ 2 ^ (d + 3) * 3 ^ (e + 1) from
      Nat.mul_dvd_mul (CyclotomicPrimaryLayerCyclicity.two_base_dvd d)
        (CyclotomicPrimaryLayerCyclicity.three_base_dvd e))

theorem two_compositum_degree (d u : ℕ) (hu : 0 < u) (hodd : Odd u) :
    (cyclotomicField (8 * u)).relfinrank
      (cyclotomicField (8 * u) ⊔ cyclotomicField (2 ^ (d + 3))) = 2 ^ d := by
  letI : NeZero (8 * u) := ⟨by positivity⟩
  rw [sup_comm, relative_sup_degree, two_intersection_base d u hu hodd,
    two_relative_degree]

theorem three_compositum_degree (e u : ℕ) (hu : 0 < u) (hcop : Nat.Coprime 3 u) :
    (cyclotomicField (3 * u)).relfinrank
      (cyclotomicField (3 * u) ⊔ cyclotomicField (3 ^ (e + 1))) = 3 ^ e := by
  letI : NeZero (3 * u) := ⟨by positivity⟩
  rw [sup_comm, relative_sup_degree, three_intersection_base e u hu hcop,
    three_relative_degree]

theorem carrier_index (a b : ℕ) :
    24 * 2 ^ a * 3 ^ b = 2 ^ (a + 3) * 3 ^ (b + 1) := by
  rw [pow_add, pow_succ]
  ring

theorem containment (a b d e : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 24 ≤ F)
    (hambient : F ≤ cyclotomicField (2 ^ (d + 3) * 3 ^ (e + 1)))
    (hdegree : (cyclotomicField 24).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) := by
  let E := cyclotomicField (2 ^ (d + 3) * 3 ^ (e + 1))
  letI : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois
    {2 ^ (d + 3) * 3 ^ (e + 1)} ℚ E
  have hAE : cyclotomicField (2 ^ (d + 3)) ≤ E :=
    cyclotomicField_le_of_dvd (dvd_mul_right _ _)
  have hBE : cyclotomicField (3 ^ (e + 1)) ≤ E :=
    cyclotomicField_le_of_dvd (dvd_mul_left _ _)
  have hKE : cyclotomicField 24 ≤ E := by
    change cyclotomicField 24 ≤ cyclotomicField (2 ^ (d + 3) * 3 ^ (e + 1))
    rw [← primary_sup]
    exact base_le_sup d e
  have hcop : Nat.Coprime
      ((cyclotomicField 24).relfinrank (cyclotomicField 24 ⊔ cyclotomicField (2 ^ (d + 3))))
      ((cyclotomicField 24).relfinrank (cyclotomicField 24 ⊔ cyclotomicField (3 ^ (e + 1)))) := by
    rw [show 24 = 8 * 3 from rfl, two_compositum_degree d 3 (by decide) (by decide)]
    change Nat.Coprime (2 ^ d)
      ((cyclotomicField (3 * 8)).relfinrank (cyclotomicField (3 * 8) ⊔ cyclotomicField (3 ^ (e + 1))))
    rw [three_compositum_degree e 8 (by decide) (by decide)]
    exact ((by decide : Nat.Coprime 2 3).pow_left d).pow_right e
  have hsplit := RelativePrimarySeparation.two_factors
    (cyclotomicField 24) (cyclotomicField (2 ^ (d + 3)))
    (cyclotomicField (3 ^ (e + 1))) F hKE hAE hBE hambient hbase
    (hambient.trans (by rw [← primary_sup]; exact sup_le_sup le_sup_right le_rfl)) hcop
  have hb := carrier_three_primary_intersections a b d e hbase hdegree
  have htwo : F ⊓ cyclotomicField (2 ^ (d + 3)) ≤ cyclotomicField (2 ^ (a + 3)) :=
    by simpa only [inf_comm] using hb.1
  have hthree : F ⊓ cyclotomicField (3 ^ (e + 1)) ≤ cyclotomicField (3 ^ (b + 1)) :=
    by simpa only [inf_comm] using hb.2
  rw [carrier_index, ← primary_sup, hsplit]
  exact sup_le (sup_le (base_le_sup a b)
    (htwo.trans le_sup_left)) (hthree.trans le_sup_right)

theorem conductor_dvd (a b d e : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 24 ≤ F)
    (hambient : F ≤ cyclotomicField (2 ^ (d + 3) * 3 ^ (e + 1)))
    (hdegree : (cyclotomicField 24).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    conductor F ∣ 24 * 2 ^ a * 3 ^ b :=
  conductor_dvd_cyclotomic_index (by positivity) (containment a b d e hbase hambient hdegree)

end Feit.CyclotomicTwoThreeSupportedBound
