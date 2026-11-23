import Feit.FiniteTorusMinimalCharacterR3
import Feit.TorusFourierWeightedR3

/-! The actual power attached to a bounded genuine dual orbit. Its character
is first descended to the actual minimal degree d, then norm-inflated to
T_(d*j). The Fourier sum is taken on that torus, never on the factorial
common level. Outside the required positive degree range the polynomial is
zero. Representative independence, weighted degree and separate symmetry
are derived from the actual constructions. -/

noncomputable section
namespace Feit.FiniteDualOrbitPowersR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusMinimalCharacterR3
open ScalarTorusNormDivisorsR3 FiniteTorusNormR3 FiniteTorusNormOrbitsR3
open BoundedPermutationOrbitsR3 MvPolynomial

section Generic
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r)) (n : ℕ)

def power (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ := by
  classical
  exact if h : 0 < j ∧ FiniteTorusDualLabelsR3.degree φ m ℂ n o * j ≤ n then
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      Fintype.ofFinite _
    fourierPower φ n _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1) h.2
      (inflate φ _ j (minimalCharacter L φ Q hφ hQ m hm n o))
  else 0

theorem power_of_bound (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) (hj : 0 < j)
    (hn : FiniteTorusDualLabelsR3.degree φ m ℂ n o * j ≤ n) :
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n o j =
      fourierPower φ n _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj) hn
        (inflate φ _ j (minimalCharacter L φ Q hφ hQ m hm n o)) := by
  classical
  simp only [power, dif_pos (And.intro hj hn)]

theorem power_weighted (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    (power L φ Q hφ hQ m hm hfinite n o j).IsWeightedHomogeneous
      (TorusFourierWeightedR3.weight φ n) (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j) := by
  classical
  unfold power
  split
  next h =>
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      Fintype.ofFinite _
    exact TorusFourierWeightedR3.fourierPower_weighted _ _ _ _ _ _
  · exact (weightedHomogeneousSubmodule ℂ _ _).zero_mem

theorem power_rename (o : BoundedDualOrbits φ m ℂ n) (j : ℕ)
    (s : ∀ _ : BoundedOrbits φ.toEquiv n, Equiv.Perm (Fin n)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s)
      (power L φ Q hφ hQ m hm hfinite n o j) = power L φ Q hφ hQ m hm hfinite n o j := by
  classical
  unfold power
  split
  next h =>
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      Fintype.ofFinite _
    exact TorusFourierWeightedR3.rename_fourierPower _ _ _ _ _ s _
  · exact map_zero _

/-- Any genuine representative at the common level, with any actual norm
descent, yields the same required-level Fourier polynomial. -/
theorem power_eq_of_representative (o : BoundedDualOrbits φ m ℂ n)
    (ξ : Characters φ m ℂ) (hξ : Quotient.mk _ ξ = o.val)
    (η : Characters φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ)
    (hη : inflateTo φ m _ (degree_dvd_level φ m ℂ n o) η = ξ)
    (j : ℕ) (hj : 0 < j) (hn : FiniteTorusDualLabelsR3.degree φ m ℂ n o * j ≤ n) :
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
      Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n o j =
      fourierPower φ n _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj) hn
        (inflate φ _ j η) := by
  classical
  letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
    hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 hj)
  letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o * j)) :=
    Fintype.ofFinite _
  rw [power_of_bound L φ Q hφ hQ m hm hfinite n o j hj hn]
  exact inflated_fourier_sameCycle φ _ j ℂ n _ hn
    (minimalCharacter_sameCycle L φ Q hφ hQ m hm n o ξ hξ η hη)

end Generic

section Scalar
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem linear_power_conditions (d : ℕ) (hd : 0 < d) :
    (Nat.card F : ℤ) ^ d ≠ 1 ∧ (Nat.card F : ℤ) ^ d ≠ -1 := by
  refine ⟨card_pow_ne_one F d hd, ?_⟩
  have h : 0 ≤ (Nat.card F : ℤ) ^ d := pow_nonneg (by positivity) _
  omega

theorem unitary_power_conditions (d : ℕ) (hd : 0 < d) :
    (-(Nat.card F : ℤ)) ^ d ≠ 1 ∧ (-(Nat.card F : ℤ)) ^ d ≠ -1 :=
  ⟨negative_card_pow_ne_one F d hd, ScalarTorusNormR3.negative_card_pow_ne_neg_one F d⟩

def linearPower (n : ℕ) (o : LinearDualOrbits F L n) (j : ℕ) :
    MvPolynomial (FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n × Fin n) ℂ :=
  power L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) n o j

def unitaryPower (n : ℕ) (o : UnitaryDualOrbits F L n) (j : ℕ) :
    MvPolynomial (FiniteScalarFrobeniusOrbitsR3.UnitaryOrbits F L n × Fin n) ℂ :=
  power L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) n o j

theorem linearPower_weighted (n : ℕ) (o : LinearDualOrbits F L n) (j : ℕ) :
    (linearPower F L n o j).IsWeightedHomogeneous
      (TorusFourierWeightedR3.weight (scalarFrobenius F L) n)
      (FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o * j) :=
  power_weighted _ _ _ _ _ _ _ _ _ _ _

theorem unitaryPower_weighted (n : ℕ) (o : UnitaryDualOrbits F L n) (j : ℕ) :
    (unitaryPower F L n o j).IsWeightedHomogeneous
      (TorusFourierWeightedR3.weight (inverseFrobenius F L) n)
      (FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o * j) :=
  power_weighted _ _ _ _ _ _ _ _ _ _ _

theorem linearPower_rename (n : ℕ) (o : LinearDualOrbits F L n) (j : ℕ)
    (s : ∀ _ : FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n, Equiv.Perm (Fin n)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (linearPower F L n o j) =
      linearPower F L n o j := power_rename _ _ _ _ _ _ _ _ _ _ _ s

theorem unitaryPower_rename (n : ℕ) (o : UnitaryDualOrbits F L n) (j : ℕ)
    (s : ∀ _ : FiniteScalarFrobeniusOrbitsR3.UnitaryOrbits F L n, Equiv.Perm (Fin n)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (unitaryPower F L n o j) =
      unitaryPower F L n o j := power_rename _ _ _ _ _ _ _ _ _ _ _ s

end Scalar
end Feit.FiniteDualOrbitPowersR3
