import Feit.GradedMatrixDatumActionR3
import Mathlib.Algebra.Polynomial.Roots

/-! The integer-weight diagonal cocharacter as an actual homomorphism on field
units. Over an infinite field, distinct integer powers are separated by some
unit, so its pointwise centralizer is exactly matrix grade zero. This proves
the equivalence with the genuine integer-projector datum, without identifying
integer weights from finite-field points or asserting an algebraic morphism. -/

noncomputable section
namespace Feit.IntegerWeightCocharacterR3
open MatrixWeightTracePairingR2 GradedMatrixDatumActionR3

section Separation
variable (K : Type*) [Field K] [Infinite K]

/-- An infinite field cannot have a positive common exponent for all units. -/
theorem exists_unit_pow_ne_one (m : ℕ) (hm : 0 < m) :
    ∃ t : Kˣ, t ^ m ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have he : (Polynomial.X ^ (m + 1) : Polynomial K) = Polynomial.X := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · have hp : x ^ m = 1 := congrArg Units.val (h (Units.mk0 x hx))
      rw [pow_succ, hp, one_mul]
  have hd := congrArg Polynomial.natDegree he
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, one_mul] at hd
  omega

/-- Actual unit-valued integer characters distinguish every pair of weights. -/
theorem exists_unit_zpow_ne (a b : ℤ) (hab : a ≠ b) :
    ∃ t : Kˣ, t ^ a ≠ t ^ b := by
  have hn : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)
  obtain ⟨t, ht⟩ := exists_unit_pow_ne_one K (a - b).natAbs hn
  refine ⟨t, fun he => ht (pow_natAbs_eq_one.mpr ?_)⟩
  rw [zpow_sub, he, mul_inv_cancel]

end Separation

variable (K : Type*) [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℤ)

/-- The diagonal matrix unit with literal integer powers, including negative weights. -/
def diagonalUnit (t : Kˣ) : (Matrix n n K)ˣ where
  val := Matrix.diagonal (fun i => ((t ^ w i : Kˣ) : K))
  inv := Matrix.diagonal (fun i => (((t ^ w i)⁻¹ : Kˣ) : K))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => ((t ^ w i : Kˣ) : K) * (((t ^ w i)⁻¹ : Kˣ) : K)) =
        (fun _ : n => (1 : K)) := funext fun i => Units.val_inv (t ^ w i)
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => (((t ^ w i)⁻¹ : Kˣ) : K) * ((t ^ w i : Kˣ) : K)) =
        (fun _ : n => (1 : K)) := funext fun i => Units.inv_val (t ^ w i)
    rw [h, Matrix.diagonal_one]

/-- The actual homomorphism t ↦ diag(t^(w_i)) on all field units. -/
def cocharacter : Kˣ →* (Matrix n n K)ˣ where
  toFun := diagonalUnit K w
  map_one' := by
    apply Units.ext
    simp [diagonalUnit]
  map_mul' t u := by
    apply Units.ext
    change Matrix.diagonal (fun i => (((t * u) ^ w i : Kˣ) : K)) =
      Matrix.diagonal (fun i => ((t ^ w i : Kˣ) : K)) *
        Matrix.diagonal (fun i => ((u ^ w i : Kˣ) : K))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_zpow, Units.val_mul]

@[simp] theorem cocharacter_matrix (t : Kˣ) :
    (cocharacter K w t).val = Matrix.diagonal (fun i => ((t ^ w i : Kˣ) : K)) := rfl

/-- Equality of the two pointwise centralizers requires the infinite field,
not just its finite subfield of rational points. -/
theorem commutes_cocharacter_iff_grade_zero [Infinite K] (x : Matrix n n K) :
    (∀ t : Kˣ, x * (cocharacter K w t).val = (cocharacter K w t).val * x) ↔
      x ∈ grade K w 0 := by
  constructor
  · intro h i j hij
    have hw : w i ≠ w j := by omega
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne K (w i) (w j) hw
    by_contra hx
    have he := congrArg (fun A : Matrix n n K => A i j) (h t)
    simp only [cocharacter_matrix, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have ht' : ((t ^ w i : Kˣ) : K) = ((t ^ w j : Kˣ) : K) :=
      mul_right_cancel₀ hx (he.symm.trans (mul_comm _ _))
    exact ht (Units.ext ht')
  · intro hx t
    ext i j
    simp only [cocharacter_matrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : w i = w j
    · rw [hij, mul_comm]
    · rw [hx i j (by omega), zero_mul, mul_zero]

theorem commutes_cocharacter_iff_projectors [Infinite K] (x : Matrix n n K) :
    (∀ t : Kˣ, x * (cocharacter K w t).val = (cocharacter K w t).val * x) ↔
      ∀ a, x * weightProjector K n w a = weightProjector K n w a * x := by
  rw [commutes_cocharacter_iff_grade_zero, commutes_projectors_iff_grade_zero]

/-- Exact equality of the datum stabilizer with the simultaneous pointwise
cocharacter centralizer and operator centralizer, in actual matrix units. -/
theorem mem_stabilizer_datum_iff_cocharacter [Infinite K]
    (D : Matrix n n K) (u : (Matrix n n K)ˣ) :
    u ∈ MulAction.stabilizer (Matrix n n K)ˣ (datum K n w D) ↔
      (∀ t : Kˣ, u * cocharacter K w t = cocharacter K w t * u) ∧
        D * u.val = u.val * D := by
  rw [mem_stabilizer_datum_iff]
  constructor
  · rintro ⟨hg, hD⟩
    exact ⟨fun t => Units.ext ((commutes_cocharacter_iff_grade_zero K w u.val).mpr hg t), hD⟩
  · rintro ⟨h, hD⟩
    exact ⟨(commutes_cocharacter_iff_grade_zero K w u.val).mp
      (fun t => congrArg Units.val (h t)), hD⟩

end Feit.IntegerWeightCocharacterR3
