import Feit.FiniteDualOrbitPowersR3
import Feit.TorusFourierCoefficientFieldR3

/-! Field control for the actual minimal-degree Fourier powers. Surjectivity
of the genuine scalar-torus norm proves that minimal descent preserves the
common-level character field exactly. Required-level norm inflation and the
literal Fourier sum then preserve any field containing those values. -/

noncomputable section
namespace Feit.TorusDualPowerFieldR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open ScalarTorusNormDivisorsR3 FiniteTorusNormR3 FiniteDualOrbitPowersR3
open BoundedPermutationOrbitsR3 TorusFourierCoefficientFieldR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)

theorem minimalCharacter_field_eq (o : BoundedDualOrbits φ m ℂ n) :
    characterField (fun x => (minimalCharacter L φ Q hφ hQ m hm n o x : ℂ)) =
      characterField (fun x => (representative φ m n o x : ℂ)) := by
  have hd := (degree_bounds φ m ℂ n o).1
  have he := characterField_comp_eq_of_surjective
    (fun x => (minimalCharacter L φ Q hφ hQ m hm n o x : ℂ))
    (normTo φ m _ (degree_dvd_level φ m ℂ n o))
    (normTo_surjective_of_power L φ Q hφ m _ hm hd
      (degree_dvd_level φ m ℂ n o) (hQ _ hd).2)
  have hv : (fun x => (minimalCharacter L φ Q hφ hQ m hm n o x : ℂ)) ∘
      normTo φ m _ (degree_dvd_level φ m ℂ n o) =
      fun x => (representative φ m n o x : ℂ) := by
    funext x
    exact congrArg (fun ξ : Characters φ m ℂ => (ξ x : ℂ))
      (minimalCharacter_inflate L φ Q hφ hQ m hm n o)
  rw [hv] at he
  exact he.symm

theorem minimalCharacter_mem (o : BoundedDualOrbits φ m ℂ n)
    (K : IntermediateField ℚ ℂ)
    (hK : ∀ x, (representative φ m n o x : ℂ) ∈ K) (x) :
    (minimalCharacter L φ Q hφ hQ m hm n o x : ℂ) ∈ K := by
  apply (characterField_le_iff.mpr hK)
  rw [← minimalCharacter_field_eq L φ Q hφ hQ m hm n o]
  exact mem_characterField _ x

variable (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))

theorem power_coeff_mem (o : BoundedDualOrbits φ m ℂ n)
    (K : IntermediateField ℚ ℂ)
    (hK : ∀ x, (representative φ m n o x : ℂ) ∈ K)
    (j : ℕ) (a : (BoundedOrbits φ.toEquiv n × Fin n) →₀ ℕ) :
    (power L φ Q hφ hQ m hm hfinite n o j).coeff a ∈ K := by
  classical
  unfold power
  split
  next hj =>
    let : Finite (fixedTorus φ (degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj.1)
    let : Fintype (fixedTorus φ (degree φ m ℂ n o * j)) := Fintype.ofFinite _
    exact fourierPower_coeff_mem φ n _ _ hj.2 K _
      (fun x => minimalCharacter_mem L φ Q hφ hQ m hm n o K hK
        (norm φ _ j x)) a
  · simpa only [MvPolynomial.coeff_zero] using K.zero_mem

theorem power_coeff_mem_characterField (o : BoundedDualOrbits φ m ℂ n)
    (j : ℕ) (a : (BoundedOrbits φ.toEquiv n × Fin n) →₀ ℕ) :
    (power L φ Q hφ hQ m hm hfinite n o j).coeff a ∈
      characterField (fun x => (representative φ m n o x : ℂ)) :=
  power_coeff_mem L φ Q hφ hQ m hm n hfinite o _ (mem_characterField _) j a

end Feit.TorusDualPowerFieldR4
