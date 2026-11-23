import Feit.FiniteTorusDomainFourierR6

/-! Domain covariance of the actual minimal-character Fourier powers.
The comparison uses the existing norm descent and same-cycle independence;
the transformed minimal character is not an additional input. -/

noncomputable section
namespace Feit.FiniteTorusDomainPowersR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteTorusCommonLevelPowersR4
open ScalarTorusNormDivisorsR3 FiniteDualOrbitPowersR3
open FiniteTorusDomainActionR6 FiniteTorusDomainFourierR6

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ e : MulAut Lˣ) (hc : Commute φ e)
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)

theorem minimalCharacter_domain (o : BoundedDualOrbits φ m ℂ n) :
    let E := dualEquiv φ e hc ℂ m n
    Equiv.Perm.SameCycle (characterFrobenius φ (degree φ m ℂ n (E o)) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ m hm n (E o))
      (characterEquiv φ e hc ℂ (degree φ m ℂ n (E o))
        (minimalCharacterAt L φ Q hφ hQ m hm n o (degree φ m ℂ n (E o))
          (dualEquiv_degree φ e hc ℂ m n o).symm)) := by
  let E := dualEquiv φ e hc ℂ m n
  let d := degree φ m ℂ n (E o)
  have heq : degree φ m ℂ n o = d := (dualEquiv_degree φ e hc ℂ m n o).symm
  apply minimalCharacter_sameCycle L φ Q hφ hQ m hm n (E o)
    (characterEquiv φ e hc ℂ m (representative φ m n o))
  · change Quotient.mk _ (characterEquiv φ e hc ℂ m (representative φ m n o)) =
      PermutationSquareOrbitEquivR6.orbitMap _ _ (characterEquiv_commute φ e hc ℂ m) o.val
    rw [← representative_orbit φ m n o]
    rfl
  · rw [← characterEquiv_inflateTo,
      minimalCharacterAt_inflate L φ Q hφ hQ m hm n o d heq]

theorem power_domain
    (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
    (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    outerMap φ e hc n (power L φ Q hφ hQ m hm hfinite n o j) =
      power L φ Q hφ hQ m hm hfinite n (dualEquiv φ e hc ℂ m n o) j := by
  classical
  letI : Finite (BoundedPermutationOrbitsR3.BoundedOrbits φ.toEquiv n) :=
    BoundedPermutationOrbitsR3.finite_boundedOrbits _ n (fun r hr => by
      letI : Finite (fixedTorus φ r) := hfinite r hr
      change Set.Finite (fixedTorus φ r : Set Lˣ)
      exact Set.toFinite _)
  letI : Fintype (BoundedPermutationOrbitsR3.BoundedOrbits φ.toEquiv n) := Fintype.ofFinite _
  let E := dualEquiv φ e hc ℂ m n
  have heq : degree φ m ℂ n o = degree φ m ℂ n (E o) :=
    (dualEquiv_degree φ e hc ℂ m n o).symm
  by_cases h : 0 < j ∧ degree φ m ℂ n (E o) * j ≤ n
  · letI : Finite (fixedTorus φ (degree φ m ℂ n (E o) * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n (E o)).1 h.1)
    letI : Fintype (fixedTorus φ (degree φ m ℂ n (E o) * j)) := Fintype.ofFinite _
    rw [power_eq_atDegree L φ Q hφ hQ m hm hfinite n o _ heq j h.1 h.2,
      power_of_bound L φ Q hφ hQ m hm hfinite n (E o) j h.1 h.2,
      fourierPower_domain, characterEquiv_inflate]
    exact (FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ n _ h.2
      (minimalCharacter_domain L φ e hc Q hφ hQ m hm n o)).symm
  · have hlow : ¬ (0 < j ∧ degree φ m ℂ n o * j ≤ n) := by simpa only [heq] using h
    simp only [power, dif_neg hlow, map_zero]
    split_ifs with hh
    · exact False.elim (h hh)
    · rfl

end Feit.FiniteTorusDomainPowersR6
