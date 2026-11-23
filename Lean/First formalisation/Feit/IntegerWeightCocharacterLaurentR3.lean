import Feit.IntegerWeightCocharacterR3
import Feit.CenteredJordanSumR2
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Explicit Laurent-polynomial coordinates for the integer-weight cocharacter.
The coordinate matrix is invertible over the Laurent-polynomial ring itself;
evaluation at any field unit recovers the previously constructed homomorphism.
Its determinant is the monomial with exponent the sum of the weights. Centered
Jordan strings have sum zero, so both the coordinate determinant and every
evaluated determinant are one. This is an explicit coordinate witness, not a
construction in the category of schemes. -/

noncomputable section
namespace Feit.IntegerWeightCocharacterLaurentR3

open IntegerWeightCocharacterR3

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℤ)

/-- The actual Laurent coordinate matrix, with its explicit Laurent inverse. -/
def coordinates : (Matrix n n (LaurentPolynomial K))ˣ where
  val := Matrix.diagonal (fun i => LaurentPolynomial.T (w i))
  inv := Matrix.diagonal (fun i => LaurentPolynomial.T (-w i))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      Matrix.diagonal_one]

@[simp] theorem coordinates_matrix :
    (coordinates K w).val = Matrix.diagonal (fun i => LaurentPolynomial.T (w i)) := rfl

@[simp] theorem coordinates_inverse :
    ((coordinates K w)⁻¹).val = Matrix.diagonal (fun i => LaurentPolynomial.T (-w i)) := rfl

/-- Evaluate every Laurent coordinate at an actual nonzero scalar. -/
def evaluation (t : Kˣ) :
    (Matrix n n (LaurentPolynomial K))ˣ →* (Matrix n n K)ˣ :=
  Units.map ((LaurentPolynomial.eval₂ (RingHom.id K) t).mapMatrix).toMonoidHom

/-- The coordinate witness evaluates to exactly the original cocharacter. -/
@[simp] theorem evaluation_coordinates (t : Kˣ) :
    evaluation K t (coordinates K w) = cocharacter K w t := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst j
    simp [evaluation, coordinates, cocharacter_matrix]
  · simp [evaluation, coordinates, cocharacter_matrix, hij]

theorem determinant_coordinates :
    Matrix.det (coordinates K w).val = LaurentPolynomial.T (∑ i, w i) := by
  rw [coordinates_matrix, Matrix.det_diagonal]
  have h (s : Finset n) :
      (∏ i ∈ s, (LaurentPolynomial.T (w i) : LaurentPolynomial K)) =
        LaurentPolynomial.T (∑ i ∈ s, w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LaurentPolynomial.T_add]
  exact h Finset.univ

/-- The ordinary determinant follows by actual evaluation of the coordinate determinant. -/
theorem determinant_cocharacter (t : Kˣ) :
    Matrix.det (cocharacter K w t).val = ((t ^ (∑ i, w i) : Kˣ) : K) := by
  let ev := LaurentPolynomial.eval₂ (RingHom.id K) t
  calc
    Matrix.det (cocharacter K w t).val =
        Matrix.det ((coordinates K w).val.map ev) := by
      rw [← evaluation_coordinates K w t]
      rfl
    _ = ev (Matrix.det (coordinates K w).val) := (ev.map_det _).symm
    _ = ((t ^ (∑ i, w i) : Kˣ) : K) := by
      rw [determinant_coordinates]
      exact LaurentPolynomial.eval₂_T (RingHom.id K) t _

theorem determinant_coordinates_eq_one (hw : ∑ i, w i = 0) :
    Matrix.det (coordinates K w).val = 1 := by
  rw [determinant_coordinates, hw, LaurentPolynomial.T_zero]

theorem determinant_cocharacter_eq_one (hw : ∑ i, w i = 0) (t : Kˣ) :
    Matrix.det (cocharacter K w t).val = 1 := by
  rw [determinant_cocharacter, hw, zpow_zero, Units.val_one]

end Feit.IntegerWeightCocharacterLaurentR3

namespace Feit.CenteredJordanSumR2

/-- The literal centered integer weights of each Jordan string sum to zero. -/
theorem string_weights_sum_zero (d : ℕ) :
    ∑ i : Fin d, CenteredJordanStringsR2.weight d i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin d))
    (CenteredJordanStringsR2.weight d)
  change (∑ i : Fin d, CenteredJordanStringsR2.weight d i.rev) =
    ∑ i : Fin d, CenteredJordanStringsR2.weight d i at h
  simp only [CenteredJordanStringsR2.weight_rev, Finset.sum_neg_distrib] at h
  omega

variable {S : Type*} [Fintype S] (lengths : S → ℕ)

/-- No nonempty-string or characteristic restriction is needed for the sum. -/
theorem weights_sum_zero : ∑ i : Index lengths, weights lengths i = 0 := by
  rw [Fintype.sum_sigma]
  simp only [weights, string_weights_sum_zero, Finset.sum_const_zero]

variable (K : Type*) [Field K] [DecidableEq S]

theorem cocharacter_laurent_det_one :
    Matrix.det (IntegerWeightCocharacterLaurentR3.coordinates K (weights lengths)).val = 1 :=
  IntegerWeightCocharacterLaurentR3.determinant_coordinates_eq_one K (weights lengths)
    (weights_sum_zero lengths)

theorem cocharacter_det_one (t : Kˣ) :
    Matrix.det (IntegerWeightCocharacterR3.cocharacter K (weights lengths) t).val = 1 :=
  IntegerWeightCocharacterLaurentR3.determinant_cocharacter_eq_one K (weights lengths)
    (weights_sum_zero lengths) t

end Feit.CenteredJordanSumR2
