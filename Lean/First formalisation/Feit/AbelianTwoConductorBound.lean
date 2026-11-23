import Feit.CyclotomicAbsoluteDegreeLayers
import Feit.CyclotomicRamificationConductor

/-! The conductor calculation in `exc:abelian-two-bound`. An actual
cyclotomic subfield of degree dividing 2^a, unramified at the odd primes
outside r, lies in Q(zeta_(4*2^a*r)). The proof uses actual cyclotomic
layers and ramification, not a supplied Dirichlet-character bound. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.AbelianTwoConductorBound
open NumberField CyclotomicAbsoluteDegreeLayers

theorem odd_prime_conductor_exponent_le_one
    (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    {a p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hdegree : Module.finrank ℚ C ∣ 2 ^ a) :
    (conductor C).factorization p ≤ 1 := by
  have hc := conductor_pos hC
  by_cases hpc : p ∣ conductor C
  · let m := ordCompl[p] (conductor C)
    have hm : 0 < m := Nat.ordCompl_pos p hc.ne'
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hc.ne'
    let d := (conductor C).factorization p - 1
    have hd : d + 1 = (conductor C).factorization p :=
      Nat.sub_add_cancel (hp.factorization_pos_of_dvd hc.ne' hpc)
    have hn : (p * m) * p ^ d = conductor C := by
      rw [show p * m * p ^ d = p ^ (d + 1) * m by ring, hd]
      exact Nat.ordProj_mul_ordCompl_eq_self (conductor C) p
    have hcop : (Module.finrank ℚ C).Coprime p :=
      (((Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm).pow_left a).of_dvd_left hdegree
    have hambient : C ≤ cyclotomicField ((p * m) * p ^ d) := by
      rw [hn]
      exact le_cyclotomicField_conductor hC
    have hcontain := prime_layer_containment (n := p * m) (p := p) (d := d)
      (Nat.mul_pos hp.pos hm) hp (dvd_mul_right p m) C hambient hcop
    have hdiv := conductor_dvd_cyclotomic_index (Nat.mul_pos hp.pos hm) hcontain
    have hval := (Nat.factorization_le_iff_dvd hc.ne' (Nat.mul_pos hp.pos hm).ne').mpr hdiv p
    simpa [Nat.factorization_mul hp.ne_zero hm.ne', hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hpm] using hval
  · simp [Nat.factorization_eq_zero_of_not_dvd hpc]

theorem two_conductor_exponent_le
    (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    {a : ℕ} (hdegree : Module.finrank ℚ C ∣ 2 ^ a) :
    (conductor C).factorization 2 ≤ a + 2 := by
  have hc := conductor_pos hC
  let m := ordCompl[2] (conductor C)
  have hm : 0 < m := Nat.ordCompl_pos 2 hc.ne'
  have h2m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hc.ne'
  let d := (conductor C).factorization 2
  have hn : 2 ^ d * m = conductor C := Nat.ordProj_mul_ordCompl_eq_self (conductor C) 2
  letI : NeZero (conductor C) := ⟨hc.ne'⟩
  letI : NeZero (4 * m) := ⟨by positivity⟩
  letI : FiniteDimensional ℚ C :=
    RelativePrimarySeparation.finite_of_le (le_cyclotomicField_conductor hC)
  letI : IsAbelianGalois ℚ C :=
    AbelianFieldModularity.subfield_isAbelianGalois hc C (le_cyclotomicField_conductor hC)
  have hamb : C ≤ cyclotomicField ((4 * m) * 2 ^ d) := by
    apply (le_cyclotomicField_conductor hC).trans
    apply cyclotomicField_le_of_dvd
    refine ⟨4, ?_⟩
    rw [← hn]
    ring
  have hcontain := dyadic_layer_containment (by positivity : 0 < 4 * m)
    (dvd_mul_right 4 m) a d (F := cyclotomicField (4 * m) ⊔ C) le_sup_left
    (sup_le (cyclotomicField_le_of_dvd (dvd_mul_right _ _)) hamb)
    ((compositum_relative_degree_dvd_absolute C (cyclotomicField (4 * m))).trans hdegree)
  have hdiv := conductor_dvd_cyclotomic_index (by positivity : 0 < (4 * m) * 2 ^ a)
    (le_sup_right.trans hcontain)
  have hval := (Nat.factorization_le_iff_dvd hc.ne'
    (by positivity : (4 * m) * 2 ^ a ≠ 0)).mpr hdiv 2
  have hfour : (4 : ℕ).factorization 2 = 2 := by
    simpa using (Nat.factorization_pow_self (n := 2) Nat.prime_two)
  simpa [Nat.factorization_mul, hm.ne', Nat.factorization_eq_zero_of_not_dvd h2m,
    Nat.factorization_pow_self Nat.prime_two, Nat.prime_two.factorization_self,
    hfour, Nat.add_comm] using hval

/-- The literal conductor bound, with actual finite-prime unramifiedness.
Squarefreeness of r is not needed for this containment. -/
theorem conductor_dvd (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    {a r : ℕ} (hr : 0 < r) (hdegree : Module.finrank ℚ C ∣ 2 ^ a)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    conductor C ∣ 4 * 2 ^ a * r := by
  apply (Nat.factorization_le_iff_dvd (conductor_pos hC).ne' (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      have h := two_conductor_exponent_le C hC hdegree
      have hfac := (Nat.factorization_le_iff_dvd
        (by positivity : 2 ^ (a + 2) ≠ 0) (by positivity : 4 * 2 ^ a * r ≠ 0)).mpr
        (show 2 ^ (a + 2) ∣ 4 * 2 ^ a * r by
          rw [show 2 ^ (a + 2) = 4 * 2 ^ a by rw [pow_add]; ring]
          exact dvd_mul_right _ _) 2
      exact h.trans (by simpa [Nat.factorization_pow_self Nat.prime_two,
        Nat.prime_two.factorization_self] using hfac)
    · by_cases hpr : p ∣ r
      · have h1 := odd_prime_conductor_exponent_le_one C hC hp hp2 hdegree
        have hpos := hp.factorization_pos_of_dvd (by positivity : 4 * 2 ^ a * r ≠ 0)
          (hpr.trans (dvd_mul_left r (4 * 2 ^ a)))
        exact h1.trans hpos
      · letI : Fact p.Prime := ⟨hp⟩
        have hnot := CyclotomicRamificationConductor.prime_not_dvd_conductor_of_unramified
          C hC p (he p hp hp2 hpr)
        simp [Nat.factorization_eq_zero_of_not_dvd hnot]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem field_le (C : IntermediateField ℚ ℂ) (hC : HasCyclotomicConductor C)
    {a r : ℕ} (hr : 0 < r) (hdegree : Module.finrank ℚ C ∣ 2 ^ a)
    (he : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ r →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    C ≤ cyclotomicField (4 * 2 ^ a * r) :=
  (le_cyclotomicField_conductor hC).trans
    (cyclotomicField_le_of_dvd (conductor_dvd C hC hr hdegree he))

end Feit.AbelianTwoConductorBound
