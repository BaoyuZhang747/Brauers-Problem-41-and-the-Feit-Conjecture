import Feit.Conductor

/-! Actual prime-power cyclotomic layers used in the field paragraph of
`exc:e7-two-prime-carrier`, parts/two_prime_extensions.tex.

The degree of the literal layer Q(zeta_(n*p^d))/Q(zeta_n) is computed, and
coprime relative degree excludes every nontrivial intermediate layer. The
last specialization gives the p >= 5 exclusion for a 2^a*3^b degree bound.
This does not yet identify arbitrary ramification-supported fields with
their separate primary layers, nor assert the final global conductor bound. -/

noncomputable section
namespace Feit.CyclotomicPrimeLayer

theorem totient_mul_prime_pow {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (d : ℕ) :
    Nat.totient (n * p ^ d) = Nat.totient n * p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n * p ^ (d + 1) = p * (n * p ^ d) by ring,
      Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left hpn _), ih]
    ring

/-- This is a relative degree, computed from the actual cyclotomic fields. -/
theorem relative_degree {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (d : ℕ) :
    (cyclotomicField n).relfinrank (cyclotomicField (n * p ^ d)) = p ^ d := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (n * p ^ d) := ⟨mul_ne_zero hn.ne' (pow_ne_zero _ hp.ne_zero)⟩
  have ht := IntermediateField.finrank_bot_mul_relfinrank
    (cyclotomicField_le_of_dvd (dvd_mul_right n (p ^ d)))
  rw [cyclotomicField_finrank, cyclotomicField_finrank,
    totient_mul_prime_pow hp hpn] at ht
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn) ht

/-- A finite relative degree dividing two coprime bounds is one. -/
theorem intermediate_eq_base_of_coprime_degrees
    {K F E : IntermediateField ℚ ℂ} {L D : ℕ}
    (hKF : K ≤ F) (hFE : F ≤ E)
    (hF : K.relfinrank F ∣ L) (hE : K.relfinrank E ∣ D)
    (hcop : L.Coprime D) : F = K := by
  have hdiv : K.relfinrank F ∣ K.relfinrank E :=
    ⟨F.relfinrank E, (IntermediateField.relfinrank_mul_relfinrank hKF hFE).symm⟩
  exact le_antisymm (IntermediateField.relfinrank_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcop hF (hdiv.trans hE))) hKF

/-- A prime-power layer contributes nothing to an intermediate field whose
actual relative degree divides an integer prime to p. -/
theorem intermediate_eq_base {n p L d : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hcop : L.Coprime p)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField n ≤ F)
    (hlayer : F ≤ cyclotomicField (n * p ^ d))
    (hdegree : (cyclotomicField n).relfinrank F ∣ L) : F = cyclotomicField n := by
  apply intermediate_eq_base_of_coprime_degrees hbase hlayer hdegree
    (D := p ^ d)
  · rw [relative_degree hn hp hpn]
  · exact hcop.pow_right d

/-- The same exclusion applies to the intersection with the actual p-layer;
the whole field F need not lie in that layer. -/
theorem intersection_eq_base {n p L d : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hcop : L.Coprime p)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField n ≤ F)
    (hdegree : (cyclotomicField n).relfinrank F ∣ L) :
    F ⊓ cyclotomicField (n * p ^ d) = cyclotomicField n := by
  have hKI : cyclotomicField n ≤ F ⊓ cyclotomicField (n * p ^ d) :=
    le_inf hbase (cyclotomicField_le_of_dvd (dvd_mul_right _ _))
  apply intermediate_eq_base hn hp hpn hcop hKI inf_le_right
  exact (show (cyclotomicField n).relfinrank (F ⊓ cyclotomicField (n * p ^ d)) ∣
    (cyclotomicField n).relfinrank F from
      ⟨_, (IntermediateField.relfinrank_mul_relfinrank hKI inf_le_left).symm⟩).trans
        hdegree

theorem conductor_dvd_base {n p L d : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hcop : L.Coprime p)
    {F : IntermediateField ℚ ℂ} (hbase : cyclotomicField n ≤ F)
    (hlayer : F ≤ cyclotomicField (n * p ^ d))
    (hdegree : (cyclotomicField n).relfinrank F ∣ L) : conductor F ∣ n := by
  rw [intermediate_eq_base hn hp hpn hcop hbase hlayer hdegree]
  exact conductor_dvd_cyclotomic_index hn le_rfl

theorem two_three_power_coprime {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (a b : ℕ) : (2 ^ a * 3 ^ b).Coprime p := by
  have hp2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hp3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  exact (Nat.coprime_mul_iff_right.mpr ⟨hp2.pow_right a, hp3.pow_right b⟩).symm

/-- The literal base 24p and degree 2^a*3^b from the source carrier. -/
theorem carrier_intersection_eq_base {p : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (a b d : ℕ) {F : IntermediateField ℚ ℂ}
    (hbase : cyclotomicField (24 * p) ≤ F)
    (hdegree : (cyclotomicField (24 * p)).relfinrank F ∣ 2 ^ a * 3 ^ b) :
    F ⊓ cyclotomicField (24 * p * p ^ d) = cyclotomicField (24 * p) :=
  intersection_eq_base (Nat.mul_pos (by decide) hp.pos) hp (dvd_mul_left _ _)
    (two_three_power_coprime hp hfive a b) hbase hdegree

end Feit.CyclotomicPrimeLayer
