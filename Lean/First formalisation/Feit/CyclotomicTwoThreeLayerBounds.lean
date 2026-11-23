import Feit.CyclotomicPrimeLayer
import Feit.CyclicRelativeFieldContainment
import Feit.CyclotomicPrimaryLayerCyclicity

/-! The actual primary intermediate-field bounds 2^(a+3) and 3^(b+1)
in `exc:e7-two-prime-carrier`. Both cyclicity and relative ambient degrees
are proved. A larger containing primary cyclotomic layer is arbitrary; the
desired smaller layer is a conclusion, never an input.

Passing from ramification outside 2,3,p to these separate primary fields is
a subsequent step, not asserted by these lemmas. -/

noncomputable section
namespace Feit.CyclotomicTwoThreeLayerBounds
open CyclotomicPrimeLayer CyclotomicPrimaryLayerCyclicity

theorem dvd_primary_factor {k p q d a b : ℕ} (hpq : p.Coprime q)
    (hprimary : k ∣ p ^ d) (hproduct : k ∣ p ^ a * q ^ b) : k ∣ p ^ a :=
  (((hpq.pow_left d).pow_right b).of_dvd_left hprimary).dvd_of_dvd_mul_right hproduct

theorem two_relative_degree (d : ℕ) :
    (cyclotomicField 8).relfinrank (cyclotomicField (2 ^ (d + 3))) = 2 ^ d := by
  rw [← two_index_eq d, mul_one]
  exact relative_degree (by decide) Nat.prime_two (by decide) d

theorem three_relative_degree (d : ℕ) :
    (cyclotomicField 3).relfinrank (cyclotomicField (3 ^ (d + 1))) = 3 ^ d := by
  rw [pow_succ']
  exact relative_degree (by decide) (by decide) (dvd_refl 3) d

/-- A field above Q(zeta_8), contained in any dyadic cyclotomic layer,
and of relative degree dividing 2^a*3^b lies in Q(zeta_(2^(a+3))). -/
theorem two_layer_containment (a b d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 8 ≤ F)
    (hambient : F ≤ cyclotomicField (2 ^ (d + 3)))
    (hdegree : (cyclotomicField 8).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ≤ cyclotomicField (2 ^ (a + 3)) := by
  by_cases had : a ≤ d
  · have hprimary : (cyclotomicField 8).relfinrank F ∣ 2 ^ d := by
      rw [← two_relative_degree d]
      exact ⟨_, (IntermediateField.relfinrank_mul_relfinrank hbase hambient).symm⟩
    have hsmall := dvd_primary_factor (by decide : Nat.Coprime 2 3) hprimary hdegree
    let E := cyclotomicField (8 * 2 ^ d * 1)
    have hKE : cyclotomicField 8 ≤ E := by
      simpa only [E, two_index_eq] using cyclotomicField_le_of_dvd (two_base_dvd d)
    have hFE : F ≤ E := by simpa only [E, two_index_eq] using hambient
    have hLE : cyclotomicField (2 ^ (a + 3)) ≤ E := by
      simpa only [E, two_index_eq] using
        cyclotomicField_le_of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right had 3))
    apply CyclicFieldDegreeContainment.relative_le_of_relfinrank_dvd
      hKE hFE hLE hbase (cyclotomicField_le_of_dvd (two_base_dvd a))
    · exact two_layer_isCyclic d
    · rwa [two_relative_degree a]
  · exact hambient.trans (cyclotomicField_le_of_dvd
      (pow_dvd_pow 2 (Nat.add_le_add_right (by omega : d ≤ a) 3)))

/-- The corresponding actual ternary field bound. The relative degree is
still the stated 2^a*3^b, not an artificially supplied pure-power degree. -/
theorem three_layer_containment (a b d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 3 ≤ F)
    (hambient : F ≤ cyclotomicField (3 ^ (d + 1)))
    (hdegree : (cyclotomicField 3).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ≤ cyclotomicField (3 ^ (b + 1)) := by
  by_cases hbd : b ≤ d
  · have hprimary : (cyclotomicField 3).relfinrank F ∣ 3 ^ d := by
      rw [← three_relative_degree d]
      exact ⟨_, (IntermediateField.relfinrank_mul_relfinrank hbase hambient).symm⟩
    have hsmall := dvd_primary_factor (by decide : Nat.Coprime 3 2) hprimary
      (by simpa only [mul_comm] using hdegree)
    apply CyclicFieldDegreeContainment.relative_le_of_relfinrank_dvd
      (cyclotomicField_le_of_dvd (three_base_dvd d)) hambient
      (cyclotomicField_le_of_dvd (pow_dvd_pow 3 (Nat.add_le_add_right hbd 1)))
      hbase (cyclotomicField_le_of_dvd (three_base_dvd b))
    · exact three_layer_isCyclic d
    · rwa [three_relative_degree b]
  · exact hambient.trans (cyclotomicField_le_of_dvd
      (pow_dvd_pow 3 (Nat.add_le_add_right (by omega : d ≤ b) 1)))

theorem two_conductor_dvd (a b d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 8 ≤ F)
    (hambient : F ≤ cyclotomicField (2 ^ (d + 3)))
    (hdegree : (cyclotomicField 8).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    conductor F ∣ 2 ^ (a + 3) :=
  conductor_dvd_cyclotomic_index (by positivity)
    (two_layer_containment a b d hbase hambient hdegree)

theorem three_conductor_dvd (a b d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField 3 ≤ F)
    (hambient : F ≤ cyclotomicField (3 ^ (d + 1)))
    (hdegree : (cyclotomicField 3).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    conductor F ∣ 3 ^ (b + 1) :=
  conductor_dvd_cyclotomic_index (by positivity)
    (three_layer_containment a b d hbase hambient hdegree)

end Feit.CyclotomicTwoThreeLayerBounds
