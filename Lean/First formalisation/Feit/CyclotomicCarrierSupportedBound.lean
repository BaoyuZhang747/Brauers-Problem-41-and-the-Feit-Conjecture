import Feit.CyclotomicTwoThreeSupportedBound

/-! The source's base24p conductor bound inside an actual supported ambient.
No primary degree or separation conclusion is an input. Higher p-layers
are removed by coprime relative degree before the two/three separation. -/

noncomputable section
namespace Feit.CyclotomicCarrierSupportedBound
open CyclotomicPrimeLayer CyclotomicTwoThreeSupportedBound
open CyclotomicGlobalPrimaryBounds CyclotomicIntersectionDegree

theorem ambient_eq {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p) (d e : ℕ) :
    cyclotomicField (24 * p) ⊔ cyclotomicField (2 ^ (d + 3)) ⊔
        cyclotomicField (3 ^ (e + 1)) = cyclotomicField (24 * p * 2 ^ d * 3 ^ e) := by
  have hcop := (two_three_power_coprime hp hf d e).symm
  rw [sup_assoc, primary_sup, ← carrier_index,
    cyclotomicField_sup (by positivity) (by positivity),
    show 24 * 2 ^ d * 3 ^ e = 24 * (2 ^ d * 3 ^ e) by ring,
    Nat.lcm_mul_left, hcop.lcm_eq_mul]
  congr 1
  ring

theorem two_three_containment {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b d e : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hambient : F ≤ cyclotomicField (24 * p * 2 ^ d * 3 ^ e))
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let E := cyclotomicField (24 * p * 2 ^ d * 3 ^ e)
  letI : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois
    {24 * p * 2 ^ d * 3 ^ e} ℚ E
  have hKE : cyclotomicField (24 * p) ≤ E := by
    rw [show E = cyclotomicField (24 * p) ⊔ cyclotomicField (2 ^ (d + 3)) ⊔
      cyclotomicField (3 ^ (e + 1)) from (ambient_eq hp hf d e).symm]
    exact le_sup_left.trans le_sup_left
  have hAE : cyclotomicField (2 ^ (d + 3)) ≤ E := by
    rw [show E = cyclotomicField (24 * p) ⊔ cyclotomicField (2 ^ (d + 3)) ⊔
      cyclotomicField (3 ^ (e + 1)) from (ambient_eq hp hf d e).symm]
    exact le_sup_right.trans le_sup_left
  have hBE : cyclotomicField (3 ^ (e + 1)) ≤ E := by
    rw [show E = cyclotomicField (24 * p) ⊔ cyclotomicField (2 ^ (d + 3)) ⊔
      cyclotomicField (3 ^ (e + 1)) from (ambient_eq hp hf d e).symm]
    exact le_sup_right
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have h3p : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr (by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega)
  have htwo : (cyclotomicField (24 * p)).relfinrank
      (cyclotomicField (24 * p) ⊔ cyclotomicField (2 ^ (d + 3))) = 2 ^ d := by
    simpa only [← mul_assoc, Nat.reduceMul] using
      two_compositum_degree d (3 * p) (by positivity) ((by decide : Odd 3).mul hpodd)
  have hthree : (cyclotomicField (24 * p)).relfinrank
      (cyclotomicField (24 * p) ⊔ cyclotomicField (3 ^ (e + 1))) = 3 ^ e := by
    simpa only [← mul_assoc, Nat.reduceMul] using
      three_compositum_degree e (8 * p) (by positivity)
        ((by decide : Nat.Coprime 3 8).mul_right h3p)
  have hsplit := RelativePrimarySeparation.two_factors
    (cyclotomicField (24 * p)) (cyclotomicField (2 ^ (d + 3)))
    (cyclotomicField (3 ^ (e + 1))) F hKE hAE hBE hambient hbase
    (by rwa [ambient_eq hp hf d e])
    (by rw [htwo, hthree]; exact ((by decide : Nat.Coprime 2 3).pow_left d).pow_right e)
  have hbnd := carrier_primary_intersections hp hf a b d e hbase hdegree
  have h2 : F ⊓ cyclotomicField (2 ^ (d + 3)) ≤ cyclotomicField (2 ^ (a + 3)) :=
    by simpa only [inf_comm] using hbnd.1
  have h3 : F ⊓ cyclotomicField (3 ^ (e + 1)) ≤ cyclotomicField (3 ^ (b + 1)) :=
    by simpa only [inf_comm] using hbnd.2
  rw [← ambient_eq hp hf a b, hsplit]
  exact sup_le_sup (sup_le_sup le_rfl h2) h3

theorem supported_degree {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) (h3 : 3 ∣ n)
    (d e : ℕ) :
    (cyclotomicField n).relfinrank (cyclotomicField (n * 2 ^ d * 3 ^ e)) =
      2 ^ d * 3 ^ e := by
  have ht := IntermediateField.relfinrank_mul_relfinrank
    (cyclotomicField_le_of_dvd (dvd_mul_right n (2 ^ d)))
    (cyclotomicField_le_of_dvd (dvd_mul_right (n * 2 ^ d) (3 ^ e)))
  rw [relative_degree hn Nat.prime_two h2,
    relative_degree (by positivity) Nat.prime_three (dvd_mul_of_dvd_left h3 _)] at ht
  exact ht.symm

theorem higher_p_sup {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p) (d e f : ℕ) :
    cyclotomicField (24 * p * 2 ^ d * 3 ^ e) ⊔ cyclotomicField (24 * p * p ^ f) =
      cyclotomicField (24 * p * 2 ^ d * 3 ^ e * p ^ f) := by
  rw [cyclotomicField_sup (by positivity) (by positivity),
    show 24 * p * 2 ^ d * 3 ^ e = (24 * p) * (2 ^ d * 3 ^ e) by ring,
    Nat.lcm_mul_left, ((two_three_power_coprime hp hf d e).pow_right f).lcm_eq_mul]
  congr 1
  ring

theorem containment {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b d e f : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hambient : F ≤ cyclotomicField (24 * p * 2 ^ d * 3 ^ e * p ^ f))
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : FiniteDimensional ℚ F := RelativePrimarySeparation.finite_of_le hambient
  letI : IsAbelianGalois ℚ F := AbelianFieldModularity.subfield_isAbelianGalois
    (by positivity) F hambient
  have hK2 : cyclotomicField (24 * p) ≤ cyclotomicField (24 * p * 2 ^ d * 3 ^ e) :=
    (cyclotomicField_le_of_dvd (dvd_mul_right _ _)).trans
      (cyclotomicField_le_of_dvd (dvd_mul_right _ _))
  have hKp : cyclotomicField (24 * p) ≤ cyclotomicField (24 * p * p ^ f) :=
    cyclotomicField_le_of_dvd (dvd_mul_right _ _)
  have hsplit := CoprimeFieldDecomposition.eq_sup_intersections (cyclotomicField (24 * p))
    (cyclotomicField (24 * p * 2 ^ d * 3 ^ e)) (cyclotomicField (24 * p * p ^ f))
    F hK2 hKp (by rwa [higher_p_sup hp hf d e f]) (by
      rw [supported_degree (by positivity)
        (dvd_mul_of_dvd_left (by decide : 2 ∣ 24) p)
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 24) p),
        relative_degree (by positivity) hp (dvd_mul_left p 24)]
      exact (two_three_power_coprime hp hf d e).pow_right f)
  have hpint := carrier_intersection_eq_base hp hf a b f hbase hdegree
  rw [hpint, sup_eq_left.mpr (le_inf hbase hK2)] at hsplit
  apply two_three_containment hp hf a b d e hbase _ hdegree
  rw [hsplit]
  exact inf_le_right

theorem conductor_dvd {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b d e f : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hambient : F ≤ cyclotomicField (24 * p * 2 ^ d * 3 ^ e * p ^ f))
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    conductor F ∣ 24 * p * 2 ^ a * 3 ^ b :=
  conductor_dvd_cyclotomic_index (by positivity)
    (containment hp hf a b d e f hbase hambient hdegree)

end Feit.CyclotomicCarrierSupportedBound
