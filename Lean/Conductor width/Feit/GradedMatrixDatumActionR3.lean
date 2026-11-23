import Feit.MatrixWeightTracePairingR2
import Mathlib.GroupTheory.GroupAction.Basic

/-! Actual simultaneous matrix conjugation on an integer grading and an
operator. The grading is encoded by all its literal weight projectors;
evaluating a cocharacter only on a finite field would lose integer-weight
information. No algebraic-cocharacter identification is asserted here. -/

namespace Feit.GradedMatrixDatumActionR3

variable (K : Type*) (n : Type*) [Field K] [Fintype n] [DecidableEq n]

/-- A family of matrices and an operator, with the genuine simultaneous
conjugation action. The source data below supply the actual grading family. -/
structure Datum where
  projectors : ℤ → Matrix n n K
  operator : Matrix n n K

omit [Field K] [Fintype n] [DecidableEq n] in
@[ext] theorem Datum.ext (d e : Datum K n)
    (hp : d.projectors = e.projectors) (ho : d.operator = e.operator) : d = e := by
  cases d
  cases e
  cases hp
  cases ho
  rfl

instance : MulAction (Matrix n n K)ˣ (Datum K n) where
  smul u d := ⟨fun a => u.val * d.projectors a * (u⁻¹).val,
    u.val * d.operator * (u⁻¹).val⟩
  one_smul d := by
    apply Datum.ext
    · funext a
      change (1 : Matrix n n K) * d.projectors a * 1 = d.projectors a
      simp
    · change (1 : Matrix n n K) * d.operator * 1 = d.operator
      simp
  mul_smul u v d := by
    apply Datum.ext
    · funext a
      change (u * v).val * d.projectors a * ((u * v)⁻¹).val =
        u.val * (v.val * d.projectors a * (v⁻¹).val) * (u⁻¹).val
      simp only [mul_inv_rev, Units.val_mul, mul_assoc]
    · change (u * v).val * d.operator * ((u * v)⁻¹).val =
        u.val * (v.val * d.operator * (v⁻¹).val) * (u⁻¹).val
      simp only [mul_inv_rev, Units.val_mul, mul_assoc]

@[simp] theorem smul_projectors (u : (Matrix n n K)ˣ) (d : Datum K n) (a : ℤ) :
    (u • d).projectors a = u.val * d.projectors a * (u⁻¹).val := rfl

@[simp] theorem smul_operator (u : (Matrix n n K)ˣ) (d : Datum K n) :
    (u • d).operator = u.val * d.operator * (u⁻¹).val := rfl

/-- Projection onto the actual integer weight-a coordinate space. -/
def weightProjector (w : n → ℤ) (a : ℤ) : Matrix n n K :=
  Matrix.diagonal (fun i => if w i = a then 1 else 0)

theorem weightProjector_idempotent (w : n → ℤ) (a : ℤ) :
    weightProjector K n w a * weightProjector K n w a = weightProjector K n w a := by
  rw [weightProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

/-- The concrete integer grading together with the specified operator. -/
def datum (w : n → ℤ) (D : Matrix n n K) : Datum K n := ⟨weightProjector K n w, D⟩

theorem conjugate_eq_iff_commutes (u : (Matrix n n K)ˣ) (x : Matrix n n K) :
    u.val * x * (u⁻¹).val = x ↔ u.val * x = x * u.val := by
  constructor
  · intro h
    calc
      u.val * x = (u.val * x * (u⁻¹).val) * u.val := by
        rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
      _ = x * u.val := congrArg (· * u.val) h
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- Commuting with every integer weight projector is exactly degree zero. -/
theorem commutes_projectors_iff_grade_zero (w : n → ℤ) (x : Matrix n n K) :
    (∀ a, x * weightProjector K n w a = weightProjector K n w a * x) ↔
      x ∈ MatrixWeightTracePairingR2.grade K w 0 := by
  constructor
  · intro h i j hij
    have hne : w j ≠ w i := by intro he; apply hij; omega
    have he := congrArg (fun z : Matrix n n K => z i j) (h (w i))
    simpa [weightProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hne] using he.symm
  · intro hx a
    ext i j
    by_cases hij : w i = w j
    · simp only [weightProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hij]
      split_ifs <;> simp
    · have hz := hx i j (by omega : w i - w j ≠ 0)
      simp only [weightProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hz,
        zero_mul, mul_zero]

/-- The stabilizer is derived from the actual conjugation action and the
literal grading; no centralizer-to-stabilizer assumption is supplied. -/
theorem mem_stabilizer_datum_iff (w : n → ℤ) (D : Matrix n n K)
    (u : (Matrix n n K)ˣ) :
    u ∈ MulAction.stabilizer (Matrix n n K)ˣ (datum K n w D) ↔
      u.val ∈ MatrixWeightTracePairingR2.grade K w 0 ∧ D * u.val = u.val * D := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have hp := congrArg Datum.projectors h
    have ho := congrArg Datum.operator h
    refine ⟨(commutes_projectors_iff_grade_zero K n w u.val).mp (fun a => ?_), ?_⟩
    · exact (conjugate_eq_iff_commutes K n u _).mp (congrFun hp a)
    · exact ((conjugate_eq_iff_commutes K n u D).mp ho).symm
  · rintro ⟨hg, hc⟩
    apply Datum.ext
    · funext a
      exact (conjugate_eq_iff_commutes K n u _).mpr
        ((commutes_projectors_iff_grade_zero K n w u.val).mpr hg a)
    · exact (conjugate_eq_iff_commutes K n u D).mpr hc.symm

end Feit.GradedMatrixDatumActionR3
