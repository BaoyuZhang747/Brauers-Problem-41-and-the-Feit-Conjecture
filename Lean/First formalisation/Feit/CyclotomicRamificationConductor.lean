import Feit.CyclotomicConductorInertia
import Feit.CyclotomicConductorSupport
import Feit.CyclotomicUnramifiedInertia

/-! Actual finite-prime ramification gives conductor support, and hence the
source's global conductor bounds. No inertia-fixedness, supported ambient,
primary separation, or desired conductor bound is supplied as an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclotomicRamificationConductor
open NumberField IsCyclotomicExtension Ideal

theorem prime_not_dvd_conductor_of_unramified
    (F : IntermediateField ℚ ℂ) (hF : HasCyclotomicConductor F)
    (p : ℕ) [Fact (Nat.Prime p)]
    (he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    ¬ p ∣ conductor F := by
  letI : NeZero (conductor F) := ⟨(conductor_pos hF).ne'⟩
  let E := cyclotomicField (conductor F)
  letI : NumberField E := ⟨⟩
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(p : ℤ)}) (S := 𝓞 E)
  letI := hP
  letI := hPo
  intro hpc
  exact CyclotomicConductorInertia.inertia_not_fixing_of_prime_dvd_conductor
    F hF E (le_cyclotomicField_conductor hF) p hpc P
    (CyclotomicInertia.inertia_le_fixingSubgroup_of_ramificationIdxIn_eq_one
      (conductor F) E p P F (le_cyclotomicField_conductor hF) he)

/-- Unramifiedness of both actual fields suffices for conductor support of
their compositum. The proof fixes each field by actual ambient inertia. -/
theorem prime_not_dvd_conductor_sup_of_unramified
    (K C : IntermediateField ℚ ℂ) (hK : HasCyclotomicConductor K)
    (hC : HasCyclotomicConductor C) (p : ℕ) [Fact (Nat.Prime p)]
    (heK : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1)
    (heC : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 C) = 1) :
    ¬ p ∣ conductor (K ⊔ C) := by
  have hF : HasCyclotomicConductor (K ⊔ C) := hK.sup hC
  have hc := conductor_pos hF
  letI : NeZero (conductor (K ⊔ C)) := ⟨hc.ne'⟩
  let E := cyclotomicField (conductor (K ⊔ C))
  letI : NumberField E := ⟨⟩
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(p : ℤ)}) (S := 𝓞 E)
  letI := hP
  letI := hPo
  intro hpc
  have hp : p.Prime := Fact.out
  let k := (conductor (K ⊔ C)).factorization p - 1
  let m := ordCompl[p] (conductor (K ⊔ C))
  have hmpos : 0 < m := Nat.ordCompl_pos p hc.ne'
  letI : NeZero m := ⟨hmpos.ne'⟩
  have hk : k + 1 = (conductor (K ⊔ C)).factorization p :=
    Nat.sub_add_cancel (hp.factorization_pos_of_dvd hc.ne' hpc)
  have hn : conductor (K ⊔ C) = p ^ (k + 1) * m := by
    rw [hk]
    exact (Nat.ordProj_mul_ordCompl_eq_self (conductor (K ⊔ C)) p).symm
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hc.ne'
  have hKE : K ≤ E := le_sup_left.trans (le_cyclotomicField_conductor hF)
  have hCE : C ≤ E := le_sup_right.trans (le_cyclotomicField_conductor hF)
  have hKm := CyclotomicInertia.le_cyclotomicField_of_ramificationIdxIn_eq_one
    (conductor (K ⊔ C)) E p P hn hm K hKE heK
  have hCm := CyclotomicInertia.le_cyclotomicField_of_ramificationIdxIn_eq_one
    (conductor (K ⊔ C)) E p P hn hm C hCE heC
  exact hm (hpc.trans (conductor_dvd_cyclotomic_index hmpos (sup_le hKm hCm)))

theorem two_three_containment (a b : ℕ) (F : IntermediateField ℚ ℂ)
    (hF : HasCyclotomicConductor F) (hbase : cyclotomicField 24 ≤ F)
    (hdegree : (cyclotomicField 24).relfinrank F ∣ 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    F ≤ cyclotomicField (24 * 2 ^ a * 3 ^ b) := by
  apply CyclotomicConductorSupport.two_three_containment a b hF hbase hdegree
  intro q hq hqd
  by_contra hs
  letI : Fact q.Prime := ⟨hq⟩
  exact prime_not_dvd_conductor_of_unramified F hF q
    (he q hq (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))) hqd

theorem carrier_containment {p : ℕ} (hp : p.Prime) (hf : 5 ≤ p)
    (a b : ℕ) (F : IntermediateField ℚ ℂ) (hF : HasCyclotomicConductor F)
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b)
    (he : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ p →
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = 1) :
    F ≤ cyclotomicField (24 * p * 2 ^ a * 3 ^ b) := by
  apply CyclotomicConductorSupport.carrier_containment hp hf a b hF hbase hdegree
  intro q hq hqd
  by_contra hs
  letI : Fact q.Prime := ⟨hq⟩
  exact prime_not_dvd_conductor_of_unramified F hF q
    (he q hq (fun h => hs (Or.inl h)) (fun h => hs (Or.inr (Or.inl h)))
      (fun h => hs (Or.inr (Or.inr h)))) hqd

end Feit.CyclotomicRamificationConductor
