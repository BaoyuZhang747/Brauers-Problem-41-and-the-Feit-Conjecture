import Feit.FiniteTorusDeterminantFourierR5
import Feit.FiniteTorusDeterminantOrbitsR5
import Feit.FiniteTorusCommonLevelPowersR4

/-! The diagonal determinant action carries every genuine minimal-character
Fourier power to the power of the actual twisted dual orbit. Minimal-character
descent is compared by its proved orbit characterization and actual norm tower;
no covariance family or character-parametrization statement is assumed. -/

noncomputable section
namespace Feit.FiniteTorusDeterminantPowersR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteTorusCommonLevelPowersR4
open ScalarTorusNormDivisorsR3 FiniteDualOrbitPowersR3
open FiniteTorusDeterminantActionR5 FiniteTorusDeterminantOrbitsR5
open FiniteTorusDeterminantFourierR5

section General
variable {T : Type*} [CommGroup T] (φ : MulAut T) (d j : ℕ)
  (R : Type*) [CommRing R]

theorem twist_inflate (hd : 0 < d) (ell : Characters φ 1 R) (ξ : Characters φ d R) :
    FiniteTorusNormR3.inflate φ d j (twist φ d R ell ξ) =
      twist φ (d*j) R ell (FiniteTorusNormR3.inflate φ d j ξ) := by
  simpa only [inflateTo_mul φ d j hd] using
    twist_inflateTo φ d R (d*j) hd (dvd_mul_right d j) ell ξ

end General

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) (ell : Characters φ 1 ℂ)

theorem minimalCharacter_twist (o : BoundedDualOrbits φ m ℂ n) :
    let e := boundedEquiv φ m ℂ n ell
    Equiv.Perm.SameCycle (characterFrobenius φ (degree φ m ℂ n (e o)) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ m hm n (e o))
      (twist φ (degree φ m ℂ n (e o)) ℂ ell
        (minimalCharacterAt L φ Q hφ hQ m hm n o (degree φ m ℂ n (e o))
          (boundedEquiv_degree φ m ℂ n ell o).symm)) := by
  let e := boundedEquiv φ m ℂ n ell
  let d := degree φ m ℂ n (e o)
  have heq : degree φ m ℂ n o = d := (boundedEquiv_degree φ m ℂ n ell o).symm
  apply minimalCharacter_sameCycle L φ Q hφ hQ m hm n (e o)
    (twist φ m ℂ ell (representative φ m n o))
  · change Quotient.mk _ (twist φ m ℂ ell (representative φ m n o)) =
      orbitMap φ m ℂ ell o.val
    rw [← representative_orbit φ m n o]
    rfl
  · rw [twist_inflateTo φ d ℂ m (degree_bounds φ m ℂ n (e o)).1,
      minimalCharacterAt_inflate L φ Q hφ hQ m hm n o d heq]

theorem power_twist
    (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    scalarMap φ n ℂ ell (power L φ Q hφ hQ m hm hfinite n o j) =
      power L φ Q hφ hQ m hm hfinite n (boundedEquiv φ m ℂ n ell o) j := by
  classical
  let e := boundedEquiv φ m ℂ n ell
  have heq : degree φ m ℂ n o = degree φ m ℂ n (e o) :=
    (boundedEquiv_degree φ m ℂ n ell o).symm
  by_cases h : 0 < j ∧ degree φ m ℂ n (e o) * j ≤ n
  · letI : Finite (fixedTorus φ (degree φ m ℂ n (e o) * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n (e o)).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n (e o) * j)) := Fintype.ofFinite _
    rw [power_eq_atDegree L φ Q hφ hQ m hm hfinite n o _ heq j h.1 h.2,
      power_of_bound L φ Q hφ hQ m hm hfinite n (e o) j h.1 h.2,
      scalarMap_fourierPower,
      ← twist_inflate φ _ j ℂ (degree_bounds φ m ℂ n (e o)).1]
    exact (FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ n _ h.2
      (minimalCharacter_twist L φ Q hφ hQ m hm n ell o)).symm
  · have hlow : ¬ (0 < j ∧ degree φ m ℂ n o * j ≤ n) := by simpa only [heq] using h
    simp only [power, dif_neg hlow, map_zero]
    split_ifs with hh
    · exact False.elim (h hh)
    · rfl

end Feit.FiniteTorusDeterminantPowersR5
