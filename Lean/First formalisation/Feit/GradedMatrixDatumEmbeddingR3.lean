import Feit.CenteredUnitaryRationalOrbitR3

/-! Literal coefficient embeddings of integer-projector data and their
compatibility with simultaneous matrix conjugation. In particular an actual
finite stabilizer element fixes the same source datum after embedding. -/

namespace Feit.GradedMatrixDatumEmbeddingR3
open GradedMatrixDatumActionR3 FiniteFieldFixedMatricesR3
open CenteredJordanSumR2 CenteredUnitaryDatumCorrectionR3

variable {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]

def map (e : K →+* L) (d : Datum K n) : Datum L n :=
  ⟨fun a => (d.projectors a).map e, d.operator.map e⟩

@[simp] theorem map_projectors (e : K →+* L) (d : Datum K n) (a : ℤ) :
    (map e d).projectors a = (d.projectors a).map e := rfl

@[simp] theorem map_operator (e : K →+* L) (d : Datum K n) :
    (map e d).operator = d.operator.map e := rfl

theorem map_smul (e : K →+* L) (u : (Matrix n n K)ˣ) (d : Datum K n) :
    map e (u • d) = unitEmbedding e u • map e d := by
  apply Datum.ext
  · funext a
    change e.mapMatrix (u.val * d.projectors a * u.inv) =
      e.mapMatrix u.val * e.mapMatrix (d.projectors a) * e.mapMatrix u.inv
    rw [map_mul, map_mul]
  · change e.mapMatrix (u.val * d.operator * u.inv) =
      e.mapMatrix u.val * e.mapMatrix d.operator * e.mapMatrix u.inv
    rw [map_mul, map_mul]

theorem map_weightProjector (e : K →+* L) (w : n → ℤ) (a : ℤ) :
    (weightProjector K n w a).map e = weightProjector L n w a := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.map_apply, weightProjector, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [weightProjector, Matrix.diagonal_apply_ne _ hij, hij]

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

omit [Fintype n] [DecidableEq n] in
theorem map_shiftOperator (e : K →+* L) :
    (shiftOperator lengths K).map e = shiftOperator lengths L := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    simp only [Matrix.map_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun r : S => JordanStringMatricesR2.shift K (lengths r)) i j hst,
      Matrix.blockDiagonal'_apply_ne (fun r : S => JordanStringMatricesR2.shift L (lengths r)) i j hst,
      map_zero]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem map_sourceDatum (e : K →+* L) :
    map e (sourceDatum K lengths) = sourceDatum L lengths := by
  apply Datum.ext
  · funext a
    exact map_weightProjector e (weights lengths) a
  · exact map_shiftOperator lengths e

omit [Fintype n] [DecidableEq n] in
theorem fixes_sourceDatum (e : K →+* L)
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ)
    (hu : u • sourceDatum K lengths = sourceDatum K lengths) :
    unitEmbedding e u • sourceDatum L lengths = sourceDatum L lengths := by
  have h := congrArg (map e) hu
  simpa only [map_smul, map_sourceDatum] using h

end Feit.GradedMatrixDatumEmbeddingR3
