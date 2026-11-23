import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Cast.CharZero

/-! A rational Laurent polynomial is detected by its actual evaluations at
positive prime units. Multiplying by one invertible monomial reduces the
claim to the finite-root theorem for an ordinary polynomial. -/

noncomputable section
namespace Feit.LaurentPrimeZeroR13

def primeUnit (p : ℕ) (hp : Nat.Prime p) : ℚˣ :=
  Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)

def primeEval (p : ℕ) (hp : Nat.Prime p) : LaurentPolynomial ℚ →+* ℚ :=
  LaurentPolynomial.eval₂ (RingHom.id ℚ) (primeUnit p hp)

theorem primeEval_T (p : ℕ) (hp : Nat.Prime p) :
    primeEval p hp (LaurentPolynomial.T 1) = (p : ℚ) := by
  simp [primeEval, primeUnit, LaurentPolynomial.eval₂_T]

theorem eq_zero_of_prime_evaluations (f : LaurentPolynomial ℚ)
    (hf : ∀ (p : ℕ) (hp : Nat.Prime p), primeEval p hp f = 0) : f = 0 := by
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  have hroots : ∀ (p : ℕ), Nat.Prime p → g.eval (p : ℚ) = 0 := by
    intro p hp
    have he : primeEval p hp (Polynomial.toLaurent g) = 0 := by
      rw [hg, map_mul, hf p hp, zero_mul]
    simpa only [primeEval, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      primeUnit, Units.val_mk0] using he
  have hinf : Set.Infinite ((fun p : ℕ => (p : ℚ)) '' {p | Nat.Prime p}) :=
    Nat.infinite_setOfPred_prime.image
      (Nat.cast_injective : Function.Injective (fun p : ℕ => (p : ℚ))).injOn
  have hz : g = 0 := Polynomial.eq_zero_of_infinite_isRoot g (hinf.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact hroots p hp))
  apply (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.mp
  rw [← hg, hz, map_zero]

end Feit.LaurentPrimeZeroR13
