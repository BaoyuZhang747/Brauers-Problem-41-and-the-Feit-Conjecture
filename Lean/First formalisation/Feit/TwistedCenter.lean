import Feit.TwistedGroupAlgebra

/-!
# The center of the actual finite abelian twisted group algebra

The center criterion is proved by comparing coefficients of actual regular
matrix products. It identifies central elements precisely with coefficients
supported on the radical of the cocycle commutator bicharacter. It makes no
claim about semisimplicity or the degrees of simple modules.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains ProjectiveObstruction
open scoped BigOperators

variable {P K : Type*} [CommGroup P] [Fintype P] [DecidableEq P] [Field K]

theorem encode_mul_regular_first_column (f : P → P → Kˣ) (hn : IsNormalized f)
    (a : P → K) (x y : P) :
    (encode f a * regular f y) (x * y) 1 = a x * (f x y : K) := by
  simp only [Matrix.mul_apply, regular, mul_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hn.2, Units.val_one, mul_one]
  rw [encode_apply]
  simp

theorem regular_mul_encode_first_column (f : P → P → Kˣ) (hn : IsNormalized f)
    (a : P → K) (x y : P) :
    (regular f y * encode f a) (x * y) 1 = a x * (f y x : K) := by
  simp only [Matrix.mul_apply, regular, encode_first_column f hn, ite_mul, zero_mul]
  have he (z : P) : x * y = y * z ↔ z = x := by
    rw [mul_comm x y, mul_left_cancel_iff, eq_comm]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_comm _ _

/-- Commutation with each twisted basis element forces its coefficient
equations by evaluation on a single entry of actual matrix products. -/
theorem coefficient_eq_of_commutes_regular
    (f : P → P → Kˣ) (hn : IsNormalized f) (a : P → K) (y : P)
    (h : encode f a * regular f y = regular f y * encode f a) (x : P) :
    a x * (f x y : K) = a x * (f y x : K) := by
  have hh := congrArg (fun M : Matrix P P K => M (x * y) 1) h
  simpa only [encode_mul_regular_first_column f hn, regular_mul_encode_first_column f hn]
    using hh

theorem commutes_regular_of_coefficient_eq
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (a : P → K) (y : P)
    (h : ∀ x, a x * (f x y : K) = a x * (f y x : K)) :
    encode f a * regular f y = regular f y * encode f a := by
  simp only [encode, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.smul_mul, Matrix.mul_smul, regular_mul f hf, regular_mul f hf,
    smul_smul, smul_smul, mul_comm y x, h x]

/-- A nonzero coefficient commutes with all basis elements exactly when
its group index belongs to the actual radical subgroup. -/
theorem commutes_regular_iff_radical_support
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) (a : P → K) :
    (∀ y, encode f a * regular f y = regular f y * encode f a) ↔
      ∀ x, a x ≠ 0 → x ∈ radical f hf := by
  constructor
  · intro h x hx
    rw [mem_radical]
    intro y
    have he : f x y = f y x := Units.ext
      (mul_left_cancel₀ hx (coefficient_eq_of_commutes_regular f hn a y (h y) x))
    simp [commutatorFactor, he]
  · intro h y
    apply commutes_regular_of_coefficient_eq f hf a y
    intro x
    by_cases hx : a x = 0
    · simp [hx]
    · have he := (mem_radical f hf x).mp (h x hx) y
      have he' : f x y = f y x := (div_eq_one.mp he)
      rw [he']

/-- Centrality in the actual unital matrix subalgebra can be tested on its
twisted basis, because every algebra element is a finite linear combination. -/
theorem element_mem_center_iff_commutes_regular
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) (a : P → K) :
    element f hf hn a ∈ Subalgebra.center K (algebra f hf hn) ↔
      ∀ y, encode f a * regular f y = regular f y * encode f a := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro h y
    exact (congrArg Subtype.val (h (basisElement f hf hn y))).symm
  · intro h B
    obtain ⟨b, rfl⟩ := element_surjective f hf hn B
    apply Subtype.ext
    change encode f b * encode f a = encode f a * encode f b
    conv_lhs => rw [encode]
    conv_rhs => rhs; rw [encode]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.smul_mul, Matrix.mul_smul, h y]

/-- The center consists exactly of radical-supported coefficient functions.
This proves the center-support assertion used in the abelian two-group
detector without assuming a twisted-algebra structure or center theorem. -/
theorem element_mem_center_iff_radical_support
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) (a : P → K) :
    element f hf hn a ∈ Subalgebra.center K (algebra f hf hn) ↔
      ∀ x, a x ≠ 0 → x ∈ radical f hf :=
  (element_mem_center_iff_commutes_regular f hf hn a).trans
    (commutes_regular_iff_radical_support f hf hn a)

/-- Equivalent zero-coefficient formulation, useful for the center basis. -/
theorem element_mem_center_iff_zero_off_radical
    (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f) (a : P → K) :
    element f hf hn a ∈ Subalgebra.center K (algebra f hf hn) ↔
      ∀ x, x ∉ radical f hf → a x = 0 := by
  rw [element_mem_center_iff_radical_support]
  constructor
  · intro h x hx
    by_contra hnz
    exact hx (h x hnz)
  · intro h x hx
    by_contra hnot
    exact hx (h x hnot)

end Feit.TwistedGroupAlgebra
