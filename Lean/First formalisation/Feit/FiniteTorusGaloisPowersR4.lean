import Feit.FiniteTorusGaloisOrbitsR4

/-! Galois covariance of the actual minimal-degree Fourier powers. The
minimal character at the transformed orbit is compared with the coefficient
transform of the actual original descent; covariance is not assumed. -/

noncomputable section
namespace Feit.FiniteTorusGaloisPowersR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open FiniteTorusCommonLevelPowersR4 ScalarTorusNormDivisorsR3
open FiniteDualOrbitPowersR3 TorusFourierCoefficientFieldR3
open FiniteTorusGaloisOrbitsR4

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem minimalCharacter_galois (o : BoundedDualOrbits φ m ℂ n) :
    let e := boundedEquiv φ m n σ
    Equiv.Perm.SameCycle (characterFrobenius φ (degree φ m ℂ n (e o)) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ m hm n (e o))
      (galoisCharacter φ (degree φ m ℂ n (e o)) σ
        (minimalCharacterAt L φ Q hφ hQ m hm n o (degree φ m ℂ n (e o))
          (boundedEquiv_degree φ m n σ o).symm)) := by
  let e := boundedEquiv φ m n σ
  let d := degree φ m ℂ n (e o)
  have heq : degree φ m ℂ n o = d := (boundedEquiv_degree φ m n σ o).symm
  apply minimalCharacter_sameCycle L φ Q hφ hQ m hm n (e o)
    (galoisCharacter φ m σ (representative φ m n o))
  · change Quotient.mk _ (galoisCharacter φ m σ (representative φ m n o)) =
      orbitMap φ m σ o.val
    rw [← representative_orbit φ m n o]
    rfl
  · rw [← galoisCharacter_inflateTo,
      minimalCharacterAt_inflate L φ Q hφ hQ m hm n o d heq]

theorem power_galois
    (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial.map σ.toRingHom (power L φ Q hφ hQ m hm hfinite n o j) =
      power L φ Q hφ hQ m hm hfinite n (boundedEquiv φ m n σ o) j := by
  classical
  let e := boundedEquiv φ m n σ
  have heq : degree φ m ℂ n o = degree φ m ℂ n (e o) :=
    (boundedEquiv_degree φ m n σ o).symm
  by_cases h : 0 < j ∧ degree φ m ℂ n (e o) * j ≤ n
  · letI : Finite (fixedTorus φ (degree φ m ℂ n (e o) * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n (e o)).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n (e o) * j)) := Fintype.ofFinite _
    rw [power_eq_atDegree L φ Q hφ hQ m hm hfinite n o _ heq j h.1 h.2,
      power_of_bound L φ Q hφ hQ m hm hfinite n (e o) j h.1 h.2,
      fourierPower_galois, galoisCharacter_inflate]
    exact (FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ n _ h.2
      (minimalCharacter_galois L φ Q hφ hQ m hm n σ o)).symm
  · have hlow : ¬ (0 < j ∧ degree φ m ℂ n o * j ≤ n) := by simpa only [heq] using h
    simp only [power, dif_neg hlow, map_zero]
    split_ifs with hh
    · exact False.elim (h hh)
    · rfl

end Feit.FiniteTorusGaloisPowersR4
