import Feit.CyclotomicGalois
import Mathlib.Data.Nat.Factorization.Basic

/-! # The conductor tests used by the conductor-width bounds

All fields here are literal rational intermediate fields of the complex numbers.
The conductor is Feit's least positive containing cyclotomic index. No external
conductor or intersection assertion is assumed.
-/

noncomputable section

namespace Feit.ConductorWidth

theorem field_finiteDimensional {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) : FiniteDimensional ℚ F := by
  obtain ⟨m, hm, hFm⟩ := hF
  letI : NeZero m := ⟨hm.ne'⟩
  exact FiniteDimensional.of_injective
    (IntermediateField.inclusion hFm).toLinearMap
    (IntermediateField.inclusion hFm).injective

theorem field_isAbelianGalois {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) : IsAbelianGalois ℚ F := by
  obtain ⟨m, hm, hFm⟩ := hF
  letI : NeZero m := ⟨hm.ne'⟩
  have hab : IsAbelianGalois ℚ (cyclotomicField m) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ (cyclotomicField m)
  exact @IsAbelianGalois.of_algHom ℚ F (cyclotomicField m) _ _ _ _ _
    (IntermediateField.inclusion hFm) hab

theorem le_cyclotomic_iff_conductor_dvd
    {E : IntermediateField ℚ ℂ} (hE : HasCyclotomicConductor E)
    {m : ℕ} (hm : 0 < m) :
    E ≤ cyclotomicField m ↔ conductor E ∣ m := by
  constructor
  · exact conductor_dvd_cyclotomic_index hm
  · intro h
    exact (le_cyclotomicField_conductor hE).trans (cyclotomicField_le_of_dvd h)

theorem conductor_bot : conductor (⊥ : IntermediateField ℚ ℂ) = 1 := by
  have h : HasCyclotomicConductor (⊥ : IntermediateField ℚ ℂ) := ⟨1, by decide, bot_le⟩
  exact Nat.le_antisymm (conductor_le (by decide : 0 < 1) bot_le)
    (conductor_pos h)

theorem conductor_sup {E F : IntermediateField ℚ ℂ}
    (hE : HasCyclotomicConductor E) (hF : HasCyclotomicConductor F) :
    conductor (E ⊔ F) = Nat.lcm (conductor E) (conductor F) := by
  apply Nat.dvd_antisymm
  · apply conductor_dvd_cyclotomic_index
      (Nat.lcm_pos (conductor_pos hE) (conductor_pos hF))
    apply sup_le
    · exact (le_cyclotomicField_conductor hE).trans
        (cyclotomicField_le_of_dvd (Nat.dvd_lcm_left _ _))
    · exact (le_cyclotomicField_conductor hF).trans
        (cyclotomicField_le_of_dvd (Nat.dvd_lcm_right _ _))
  · exact Nat.lcm_dvd
      (conductor_dvd_of_field_le le_sup_left (hE.sup hF))
      (conductor_dvd_of_field_le le_sup_right (hE.sup hF))

/-- For a divisor of `c`, failing to divide `c / p` is exactly retaining the
entire `p`-primary factor of `c`. -/
theorem full_prime_power_iff_not_dvd_div {c d p : ℕ}
    (hc : 0 < c) (hp : p.Prime) (hpc : p ∣ c) (hdc : d ∣ c) :
    p ^ c.factorization p ∣ d ↔ ¬ d ∣ c / p := by
  have hd : d ≠ 0 := by
    intro hzero
    have hz : c = 0 := by simpa only [hzero, zero_dvd_iff] using hdc
    exact hc.ne' hz
  have hdiv : c / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hc hpc) hp.pos).ne'
  have hpos : 0 < c.factorization p := hp.factorization_pos_of_dvd hc.ne' hpc
  have hle : d.factorization ≤ c.factorization :=
    (Nat.factorization_le_iff_dvd hd hc.ne').2 hdc
  rw [hp.pow_dvd_iff_le_factorization hd,
    ← Nat.factorization_le_iff_dvd hd hdiv, Nat.factorization_div hpc, hp.factorization]
  constructor
  · intro h hbad
    have hb := hbad p
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hb
    omega
  · intro hbad
    by_contra h
    apply hbad
    intro q
    by_cases hqp : q = p
    · subst q
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hqp, Nat.sub_zero]
        using hle q

/-- The full-prime-power test in Section 2, including the dyadic case. -/
theorem full_prime_power_iff_not_le
    {E F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hEF : E ≤ F) {p : ℕ} (hp : p.Prime) (hpc : p ∣ conductor F) :
    p ^ (conductor F).factorization p ∣ conductor E ↔
      ¬ E ≤ cyclotomicField (conductor F / p) := by
  have hE := hF.of_le hEF
  have hdiv : 0 < conductor F / p :=
    Nat.div_pos (Nat.le_of_dvd (conductor_pos hF) hpc) hp.pos
  rw [le_cyclotomic_iff_conductor_dvd hE hdiv]
  exact full_prime_power_iff_not_dvd_div (conductor_pos hF) hp hpc
    (conductor_dvd_of_field_le hEF hF)

/-- Minimality makes each actual conductor prime detectable. -/
theorem not_le_prime_removed
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    {p : ℕ} (hp : p.Prime) (hpc : p ∣ conductor F) :
    ¬ F ≤ cyclotomicField (conductor F / p) := by
  intro h
  have hdiv : 0 < conductor F / p :=
    Nat.div_pos (Nat.le_of_dvd (conductor_pos hF) hpc) hp.pos
  have hmin := conductor_le hdiv h
  have hlt := Nat.div_lt_self (conductor_pos hF) hp.one_lt
  omega

end Feit.ConductorWidth
