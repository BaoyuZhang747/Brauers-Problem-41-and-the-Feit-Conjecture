import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.ScalarTorusNormDivisorTowerR3

/-! Actual minimal character orbits and their required-level Fourier powers
are preserved by common-level norm inflation. The proof uses the checked
divisor tower and norm surjectivity; no stable-family equality is a premise. -/

noncomputable section
namespace Feit.FiniteTorusCommonLevelPowersR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open FiniteTorusCommonLevelOrbitsR3 ScalarTorusNormDivisorsR3
open ScalarTorusNormDivisorTowerR3 FiniteDualOrbitPowersR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)

/-- The already constructed minimal character, with its level rewritten. -/
def minimalCharacterAt (m : ℕ) (hm : 0 < m) (n : ℕ)
    (o : BoundedDualOrbits φ m ℂ n) (d : ℕ) (hd : degree φ m ℂ n o = d) :
    Characters φ d ℂ := hd ▸ minimalCharacter L φ Q hφ hQ m hm n o

theorem minimalCharacterAt_inflate (m : ℕ) (hm : 0 < m) (n : ℕ)
    (o : BoundedDualOrbits φ m ℂ n) (d : ℕ) (hd : degree φ m ℂ n o = d) :
    inflateTo φ m d (hd ▸ degree_dvd_level φ m ℂ n o)
      (minimalCharacterAt L φ Q hφ hQ m hm n o d hd) = representative φ m n o := by
  cases hd
  exact minimalCharacter_inflate L φ Q hφ hQ m hm n o

theorem power_eq_atDegree (m : ℕ) (hm : 0 < m)
    (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r)) (n : ℕ)
    (o : BoundedDualOrbits φ m ℂ n) (d : ℕ) (hd : degree φ m ℂ n o = d)
    (j : ℕ) (hj : 0 < j) (hn : d * j ≤ n) :
    letI : Finite (fixedTorus φ (d * j)) :=
      hfinite _ (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ n o).1) hj)
    letI : Fintype (fixedTorus φ (d * j)) := Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n o j =
      fourierPower φ n (d*j) (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ n o).1) hj) hn
        (FiniteTorusNormR3.inflate φ d j
          (minimalCharacterAt L φ Q hφ hQ m hm n o d hd)) := by
  cases hd
  exact power_of_bound L φ Q hφ hQ m hm hfinite n o j hj hn

variable (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)

/-- The two actual minimal characters lie in the same orbit after the proved
degree equality transports the smaller-level character. -/
theorem minimalCharacter_boundedEquiv (o : BoundedDualOrbits φ m ℂ n) :
    let e := boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
    Equiv.Perm.SameCycle (characterFrobenius φ (degree φ M ℂ n (e o)) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ M hM n (e o))
      (minimalCharacterAt L φ Q hφ hQ m hm n o (degree φ M ℂ n (e o))
        (boundedEquiv_degree L φ Q hφ hQ m M n hm hM hdiv hcover o).symm) := by
  let e := boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
  let d := degree φ M ℂ n (e o)
  have heq : degree φ m ℂ n o = d :=
    (boundedEquiv_degree L φ Q hφ hQ m M n hm hM hdiv hcover o).symm
  have hdm : d ∣ m := heq ▸ degree_dvd_level φ m ℂ n o
  have hd : 0 < d := (degree_bounds φ M ℂ n (e o)).1
  apply minimalCharacter_sameCycle L φ Q hφ hQ M hM n (e o)
    (inflateTo φ M m hdiv (representative φ m n o))
  · change Quotient.mk _ (inflateTo φ M m hdiv (representative φ m n o)) =
      FiniteTorusCommonLevelOrbitsR3.inflateOrbit φ m M hdiv ℂ o.val
    rw [← representative_orbit φ m n o]
    rfl
  · have hi := minimalCharacterAt_inflate L φ Q hφ hQ m hm n o d heq
    have ht := inflateTo_tower φ M m d hd hm hdm hdiv
      (minimalCharacterAt L φ Q hφ hQ m hm n o d heq)
    rw [hi] at ht
    exact ht.symm

/-- Fourier powers use the actual minimal-degree torus, so the genuine
common-level inflation preserves the resulting polynomial exactly. -/
theorem power_boundedEquiv
    (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    power L φ Q hφ hQ M hM hfinite n
      (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) j =
      power L φ Q hφ hQ m hm hfinite n o j := by
  classical
  let e := boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover
  have heq : degree φ m ℂ n o = degree φ M ℂ n (e o) :=
    (boundedEquiv_degree L φ Q hφ hQ m M n hm hM hdiv hcover o).symm
  by_cases h : 0 < j ∧ degree φ M ℂ n (e o) * j ≤ n
  · letI : Finite (fixedTorus φ (degree φ M ℂ n (e o) * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ M ℂ n (e o)).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ M ℂ n (e o) * j)) := Fintype.ofFinite _
    rw [power_of_bound L φ Q hφ hQ M hM hfinite n (e o) j h.1 h.2,
      power_eq_atDegree L φ Q hφ hQ m hm hfinite n o _ heq j h.1 h.2]
    exact FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ n _ h.2
      (minimalCharacter_boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o)
  · have hlow : ¬ (0 < j ∧ degree φ m ℂ n o * j ≤ n) := by simpa only [heq] using h
    simp only [power, dif_neg hlow]
    exact dif_neg h

end Feit.FiniteTorusCommonLevelPowersR4
