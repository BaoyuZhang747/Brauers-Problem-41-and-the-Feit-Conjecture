import Feit.IntegerWeightCocharacterLaurentR3
import Feit.WeightedUnipotentSubgroupsR2

/-! Faithful polynomial-coordinate semantics for the positive cocharacter
filtration. The conjugation orbit is calculated in the Laurent polynomial
ring itself, not merely on the points of a finite field. Its extension has
order at least a exactly when the original matrix belongs to weight level a.
For actual units this identifies U_a through u-1. No scheme or root-datum
interface is asserted by these coordinate identities. -/

noncomputable section
namespace Feit.CocharacterPolynomialFiltrationR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open IntegerWeightCocharacterLaurentR3

variable {K : Type*} [Field K]

/-- A Laurent monomial has polynomial order at least a precisely when its
exponent is at least a or its coefficient vanishes. -/
theorem monomial_polynomial_order_iff (c : K) (d : ℤ) (a : ℕ) :
    (∃ P : Polynomial K,
      Polynomial.toLaurent (Polynomial.X ^ a * P) =
        LaurentPolynomial.C c * LaurentPolynomial.T d) ↔ (a : ℤ) ≤ d ∨ c = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    by_cases hda : (a : ℤ) ≤ d
    · exact Or.inl hda
    · right
      have hs : Polynomial.toLaurent P =
          LaurentPolynomial.C c * LaurentPolynomial.T (d - a) := by
        calc
          _ = LaurentPolynomial.T (-(a : ℤ)) *
              (LaurentPolynomial.T (a : ℤ) * Polynomial.toLaurent P) := by
            rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
              LaurentPolynomial.T_zero, one_mul]
          _ = LaurentPolynomial.T (-(a : ℤ)) *
              (LaurentPolynomial.C c * LaurentPolynomial.T d) := by
            rw [← Polynomial.toLaurent_X_pow, ← map_mul, hP]
          _ = _ := by
            rw [← mul_assoc, mul_comm (LaurentPolynomial.T (-(a : ℤ))) (LaurentPolynomial.C c),
              mul_assoc, ← LaurentPolynomial.T_add]
            rw [show -(a : ℤ) + d = d - a by omega]
      have hPzero : P = 0 := by
        have ht := congrArg LaurentPolynomial.trunc hs
        simpa only [Polynomial.trunc_toLaurent, LaurentPolynomial.trunc_C_mul_T,
          if_neg (show ¬0 ≤ d - (a : ℤ) by omega)] using ht
      rw [hPzero, map_zero] at hs
      have hc := congrArg (fun z : LaurentPolynomial K => z.coeff (d - a)) hs
      simpa [← LaurentPolynomial.single_eq_C_mul_T] using hc.symm
  · rintro (hda | rfl)
    · refine ⟨Polynomial.monomial (d - a).toNat c, ?_⟩
      rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C_mul_T,
        Int.toNat_of_nonneg (show 0 ≤ d - (a : ℤ) by omega)]
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T (a : ℤ)) (LaurentPolynomial.C c),
        mul_assoc, ← LaurentPolynomial.T_add]
      rw [show (a : ℤ) + (d - a) = d by omega]
    · exact ⟨0, by simp⟩

variable (K) {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℤ)

/-- The literal conjugation orbit over the Laurent polynomial coordinate ring. -/
def orbit (x : Matrix n n K) : Matrix n n (LaurentPolynomial K) :=
  (coordinates K w).val * x.map LaurentPolynomial.C * ((coordinates K w)⁻¹).val

theorem orbit_apply (x : Matrix n n K) (i j : n) :
    orbit K w x i j = LaurentPolynomial.C (x i j) * LaurentPolynomial.T (w i - w j) := by
  simp only [orbit, coordinates_matrix, coordinates_inverse,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
  rw [mul_comm (LaurentPolynomial.T (w i)) (LaurentPolynomial.C (x i j)),
    mul_assoc, ← LaurentPolynomial.T_add, ← sub_eq_add_neg]

/-- An actual polynomial extension with each entry divisible by X^a.
The witness P is the matrix of polynomial quotients after removing X^a. -/
def HasPolynomialOrder (a : ℕ) (x : Matrix n n K) : Prop :=
  ∃ P : Matrix n n (Polynomial K), ∀ i j,
    Polynomial.toLaurent (Polynomial.X ^ a * P i j) = orbit K w x i j

/-- Exact identification with the existing weighted filtration, over every field. -/
theorem hasPolynomialOrder_iff (a : ℕ) (x : Matrix n n K) :
    HasPolynomialOrder K w a x ↔ x ∈ filtration K w (a : ℤ) := by
  constructor
  · rintro ⟨P, hP⟩ i j hij
    have h := (monomial_polynomial_order_iff (x i j) (w i - w j) a).mp
      ⟨P i j, (hP i j).trans (orbit_apply K w x i j)⟩
    exact h.resolve_left (by omega)
  · intro hx
    have h : ∀ i j, ∃ P : Polynomial K,
        Polynomial.toLaurent (Polynomial.X ^ a * P) = orbit K w x i j := by
      intro i j
      rw [orbit_apply]
      apply (monomial_polynomial_order_iff _ _ _).mpr
      by_cases hge : (a : ℤ) ≤ w i - w j
      · exact Or.inl hge
      · exact Or.inr (hx i j (by omega))
    choose P hP using h
    exact ⟨P, hP⟩

/-- The order predicate is exactly ordinary entrywise polynomial divisibility,
with a literal matrix equality in the Laurent coordinate ring. -/
theorem hasPolynomialOrder_iff_exists_matrix (a : ℕ) (x : Matrix n n K) :
    HasPolynomialOrder K w a x ↔
      ∃ P : Matrix n n (Polynomial K),
        (∀ i j, Polynomial.X ^ a ∣ P i j) ∧
          P.map Polynomial.toLaurent = orbit K w x := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun i j => Polynomial.X ^ a * P i j, fun i j => dvd_mul_right _ _, ?_⟩
    exact Matrix.ext hP
  · rintro ⟨P, hdiv, hP⟩
    choose Q hQ using hdiv
    refine ⟨Q, fun i j => ?_⟩
    rw [← hQ i j]
    exact congrArg (fun M : Matrix n n (LaurentPolynomial K) => M i j) hP

/-- The actual matrix-unit subgroup U_a is characterized by its cocharacter
conjugation curve having order at least a after subtracting the identity. -/
theorem mem_unitSubgroup_iff (a : ℕ) (ha : 0 < (a : ℤ)) (u : (Matrix n n K)ˣ) :
    u ∈ unitSubgroup K w (a : ℤ) ha ↔ HasPolynomialOrder K w a (u.val - 1) :=
  (hasPolynomialOrder_iff K w a (u.val - 1)).symm

/-- Evaluation of the Laurent orbit is the actual original cocharacter action. -/
theorem evaluation_orbit (t : Kˣ) (x : Matrix n n K) :
    (orbit K w x).map (LaurentPolynomial.eval₂ (RingHom.id K) t) =
      (IntegerWeightCocharacterR3.cocharacter K w t).val * x *
        ((IntegerWeightCocharacterR3.cocharacter K w t)⁻¹).val := by
  let ev := LaurentPolynomial.eval₂ (RingHom.id K) t
  have he := congrArg Units.val (evaluation_coordinates K w t)
  have hi := congrArg (fun u : (Matrix n n K)ˣ => u⁻¹.val)
    (evaluation_coordinates K w t)
  change ev.mapMatrix (orbit K w x) = _
  unfold orbit
  rw [map_mul, map_mul]
  have hx : ev.mapMatrix (x.map LaurentPolynomial.C) = x := by
    ext i j
    exact LaurentPolynomial.eval₂_C (RingHom.id K) t (x i j)
  change ev.mapMatrix (coordinates K w).val =
    (IntegerWeightCocharacterR3.cocharacter K w t).val at he
  change ev.mapMatrix ((coordinates K w)⁻¹).val =
    ((IntegerWeightCocharacterR3.cocharacter K w t)⁻¹).val at hi
  rw [he, hi, hx]

end Feit.CocharacterPolynomialFiltrationR3
