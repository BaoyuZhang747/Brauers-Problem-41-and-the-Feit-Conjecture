import Mathlib.Data.Nat.Factorization.Basic

/-! Numerical normalization of the common cyclotomic ambient in
`exc:local-global-extension`. An even positive index has the required
`2^(c+1) * u` form with u odd; the dyadic part of any divisor still divides
the actual index. These are derived facts, not ambient-choice hypotheses. -/

namespace Feit.DyadicAmbientArithmetic

/-- The extra roots requested when enlarging the common ambient. -/
def requestedModulus (m r : ℕ) : ℕ := Nat.lcm 2 (Nat.lcm m r)

theorem requestedModulus_pos {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    0 < requestedModulus m r :=
  Nat.lcm_pos (by decide) (Nat.lcm_pos hm hr)

theorem two_dvd_requestedModulus (m r : ℕ) : 2 ∣ requestedModulus m r :=
  Nat.dvd_lcm_left _ _

theorem left_dvd_requestedModulus (m r : ℕ) : m ∣ requestedModulus m r :=
  (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)

theorem right_dvd_requestedModulus (m r : ℕ) : r ∣ requestedModulus m r :=
  (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)

/-- The exponent c used in the source's notation `2^(c+1) * u`. -/
def height (n : ℕ) : ℕ := n.factorization 2 - 1

/-- The actual odd factor of the ambient index. -/
def oddPart (n : ℕ) : ℕ := ordCompl[2] n

theorem height_add_one {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    height n + 1 = n.factorization 2 :=
  Nat.sub_add_cancel (Nat.prime_two.factorization_pos_of_dvd hn.ne' h2)

theorem index_eq {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    n = 2 ^ (height n + 1) * oddPart n := by
  rw [height_add_one hn h2]
  exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

theorem oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n :=
  Nat.ordCompl_pos 2 hn.ne'

theorem oddPart_odd {n : ℕ} (hn : 0 < n) : Odd (oddPart n) :=
  Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two hn.ne' h.two_dvd)

theorem ordProj_dvd_of_dvd {m n : ℕ} (hmn : m ∣ n) : ordProj[2] m ∣ n :=
  (Nat.ordProj_dvd m 2).trans hmn

theorem padic_power_dvd_of_dvd {m n : ℕ} (hmn : m ∣ n) :
    2 ^ padicValNat 2 m ∣ n := by
  simpa only [Nat.factorization_def m Nat.prime_two] using ordProj_dvd_of_dvd hmn

/-- The exact hypotheses consumed by the dyadic inertia-image theorem. -/
theorem decomposition_and_primary_divisibility {m n : ℕ}
    (hn : 0 < n) (h2 : 2 ∣ n) (hmn : m ∣ n) :
    n = 2 ^ (height n + 1) * oddPart n ∧ Odd (oddPart n) ∧
      0 < oddPart n ∧ ordProj[2] m ∣ n ∧ 2 ^ padicValNat 2 m ∣ n :=
  ⟨index_eq hn h2, oddPart_odd hn, oddPart_pos hn,
    ordProj_dvd_of_dvd hmn, padic_power_dvd_of_dvd hmn⟩

end Feit.DyadicAmbientArithmetic
