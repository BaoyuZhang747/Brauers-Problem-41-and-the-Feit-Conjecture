import Feit.TypeA4LongestWordR13
import Feit.HeckePrimeZeroR13
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Commute

/-! The literal ordered product for the square of the actual ten-letter word.
Coefficient change preserves every factor and the entire product. The last
lemma is an intermediate reduction to actual prime identities, not a new
background input or an assertion that those identities already hold. -/

noncomputable section
namespace Feit.TypeA4AnnihilatorR13
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open TypeA4LongestWordR13 HeckeCoefficientChangeR13 LaurentPrimeZeroR13

variable {R S : Type*} [CommRing R] [CommRing S]

def annihilator (q : R) : TypeA R 5 q :=
  ((List.range 21).map (fun m =>
    delta q ^ 2 - algebraMap R (TypeA R 5 q) (q ^ m))).prod

theorem factor_commute (q : R) (m : ℕ) (x : TypeA R 5 q) :
    Commute (delta q ^ 2 - algebraMap R (TypeA R 5 q) (q ^ m)) x :=
  (show Commute (delta q ^ 2) x from delta_sq_central q x).sub_left
    (_root_.Algebra.commutes (q ^ m) x)

theorem change_delta (φ : R →+* S) (q : R) :
    changeCoefficients φ (CoxeterMatrix.A 4) (fun _ => q) (delta q) =
      delta (φ q) := by
  change changeCoefficients φ (CoxeterMatrix.A 4) (fun _ => q)
    (word (generator R (CoxeterMatrix.A 4) (fun _ => q)) longestWord) =
      word (generator S (CoxeterMatrix.A 4) (φ ∘ (fun _ => q))) longestWord
  exact change_word φ (CoxeterMatrix.A 4) (fun _ => q) longestWord

theorem change_annihilator (φ : R →+* S) (q : R) :
    changeCoefficients φ (CoxeterMatrix.A 4) (fun _ => q) (annihilator q) =
      annihilator (φ q) := by
  unfold annihilator
  rw [map_list_prod, List.map_map]
  apply congrArg (fun f : ℕ → TypeA S 5 (φ q) => ((List.range 21).map f).prod)
  funext m
  change changeCoefficients φ (CoxeterMatrix.A 4) (fun _ => q)
    (delta q ^ 2 - algebraMap R (TypeA R 5 q) (q ^ m)) =
      delta (φ q) ^ 2 - algebraMap S (TypeA S 5 (φ q)) ((φ q) ^ m)
  rw [map_sub, map_pow, change_delta φ q,
    change_scalar φ (CoxeterMatrix.A 4) (fun _ => q) (q ^ m), map_pow]
  rfl

theorem prime_specialization_zero_iff (p : ℕ) (hp : Nat.Prime p) :
    changeCoefficients (primeEval p hp) (CoxeterMatrix.A 4)
      (fun _ => LaurentPolynomial.T 1)
      (annihilator (LaurentPolynomial.T 1 : LaurentPolynomial ℚ)) = 0 ↔
        annihilator (p : ℚ) = 0 := by
  rw [change_annihilator]
  exact (congrArg (fun q : ℚ => annihilator q = 0) (primeEval_T p hp)).to_iff

theorem universal_eq_zero_of_prime (hBasis : TypeABasisInput.{0})
    (hprime : ∀ (p : ℕ), Nat.Prime p → annihilator (p : ℚ) = 0) :
    annihilator (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) = 0 := by
  apply HeckePrimeZeroR13.typeA_eq_zero_of_prime_specializations hBasis 5 (by decide)
  intro p hp
  exact (prime_specialization_zero_iff p hp).mpr (hprime p hp)

end Feit.TypeA4AnnihilatorR13
