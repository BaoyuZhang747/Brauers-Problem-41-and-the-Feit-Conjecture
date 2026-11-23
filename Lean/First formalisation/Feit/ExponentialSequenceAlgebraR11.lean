import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Algebra.Pi

/-! Algebraic exponential sequences, including injectivity after deleting
any finite initial segment. No independence hypothesis is supplied. -/
noncomputable section
open scoped BigOperators
namespace Feit.ExponentialSequenceAlgebraR11
variable (K G : Type*) [Field K] [CommGroup G] (rho : G →* Kˣ)

def powerCharacter (g : G) : Multiplicative ℕ →* K where
  toFun n := (rho g : K)^n.toAdd
  map_one' := by simp
  map_mul' n m := by simp [pow_add]

def shiftedPowers (offset : ℕ) : G →* (Multiplicative ℕ → K) where
  toFun g n := (rho g : K)^(offset+n.toAdd)
  map_one' := by ext n; simp
  map_mul' g h := by ext n; simp [mul_pow]

def evaluate (offset : ℕ) : MonoidAlgebra K G →ₐ[K] (Multiplicative ℕ → K) :=
  MonoidAlgebra.lift K (Multiplicative ℕ → K) G (shiftedPowers K G rho offset)

theorem powerCharacter_injective (hrho : Function.Injective rho) :
    Function.Injective (powerCharacter K G rho) := by
  intro g h he
  apply hrho
  apply Units.ext
  have ht := DFunLike.congr_fun he (Multiplicative.ofAdd 1)
  simpa [powerCharacter] using ht

theorem shiftedPowers_linearIndependent (hrho : Function.Injective rho) (offset : ℕ) :
    LinearIndependent K (fun g => shiftedPowers K G rho offset g) := by
  have hi := ((linearIndependent_monoidHom (Multiplicative ℕ) K).comp
    (powerCharacter K G rho) (powerCharacter_injective K G rho hrho)).units_smul
      (fun g => rho g ^ offset)
  convert hi using 1
  funext g n
  simp [shiftedPowers, powerCharacter, pow_add, Units.smul_def]
  all_goals rfl

theorem evaluate_injective (hrho : Function.Injective rho) (offset : ℕ) :
    Function.Injective (evaluate K G rho offset) := by
  intro a b hab
  apply MonoidAlgebra.coeff_injective
  apply shiftedPowers_linearIndependent K G rho hrho offset
  simpa only [evaluate, MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply] using hab

theorem evaluate_shift (offset : ℕ) (a : MonoidAlgebra K G) (n : ℕ) :
    evaluate K G rho offset a (Multiplicative.ofAdd n) =
      evaluate K G rho 0 a (Multiplicative.ofAdd (offset+n)) := by
  simp [evaluate, MonoidAlgebra.lift_apply, Finsupp.sum, shiftedPowers]

theorem eq_zero_of_tail (hrho : Function.Injective rho) (a : MonoidAlgebra K G)
    (offset : ℕ) (ha : ∀ n : ℕ,
      evaluate K G rho 0 a (Multiplicative.ofAdd (offset+n)) = 0) : a = 0 := by
  apply evaluate_injective K G rho hrho offset
  ext n
  change evaluate K G rho offset a (Multiplicative.ofAdd n.toAdd) = 0
  exact (evaluate_shift K G rho offset a n.toAdd).trans (ha n.toAdd)

theorem quotient_zero_at_zero_of_tail (hrho : Function.Injective rho)
    (a d : MonoidAlgebra K G) (hd : ∀ n : ℕ,
      evaluate K G rho 0 d (Multiplicative.ofAdd n) ≠ 0)
    (offset : ℕ) (ha : ∀ n : ℕ,
      evaluate K G rho 0 a (Multiplicative.ofAdd (offset+n)) /
        evaluate K G rho 0 d (Multiplicative.ofAdd (offset+n)) = 0) :
    evaluate K G rho 0 a (Multiplicative.ofAdd 0) /
      evaluate K G rho 0 d (Multiplicative.ofAdd 0) = 0 := by
  have hz : a = 0 := eq_zero_of_tail K G rho hrho a offset fun n =>
    (div_eq_zero_iff.mp (ha n)).resolve_right (hd (offset+n))
  simp [hz]

theorem finite_range_quotient_constant [UniqueProds G] (hrho : Function.Injective rho)
    (a d : MonoidAlgebra K G) (hd : ∀ n : ℕ,
      evaluate K G rho 0 d (Multiplicative.ofAdd n) ≠ 0)
    (E : Finset K) (hE : ∀ n : ℕ,
      evaluate K G rho 0 a (Multiplicative.ofAdd n) /
        evaluate K G rho 0 d (Multiplicative.ofAdd n) ∈ E) :
    ∀ n : ℕ, evaluate K G rho 0 a (Multiplicative.ofAdd n) /
        evaluate K G rho 0 d (Multiplicative.ofAdd n) =
      evaluate K G rho 0 a (Multiplicative.ofAdd 0) /
        evaluate K G rho 0 d (Multiplicative.ofAdd 0) := by
  classical
  let P : MonoidAlgebra K G := ∏ e ∈ E, (a - algebraMap K (MonoidAlgebra K G) e * d)
  have hP : P = 0 := by
    apply evaluate_injective K G rho hrho 0
    ext n
    simp only [P, map_prod, map_sub, map_mul, AlgHom.commutes, map_zero,
      Finset.prod_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    apply Finset.prod_eq_zero (hE n.toAdd)
    exact sub_eq_zero.mpr ((div_eq_iff (hd n.toAdd)).mp rfl)
  obtain ⟨e, he, hae⟩ := Finset.prod_eq_zero_iff.mp hP
  have hv (n : ℕ) : evaluate K G rho 0 a (Multiplicative.ofAdd n) /
      evaluate K G rho 0 d (Multiplicative.ofAdd n) = e := by
    apply (div_eq_iff (hd n)).mpr
    have h := congrArg (fun x : MonoidAlgebra K G =>
      evaluate K G rho 0 x (Multiplicative.ofAdd n)) (sub_eq_zero.mp hae)
    simpa only [map_mul, AlgHom.commutes, Pi.mul_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] using h
  intro n
  exact (hv n).trans (hv 0).symm

end Feit.ExponentialSequenceAlgebraR11
