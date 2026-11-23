import Feit.ProjectiveCochains
import Feit.MatrixReturns

/-!
# Deriving the scalar cochain identity from projective intertwiners

The algebraic step in the pinned round-08 `parts/reduction.tex`, equation
`red:cochain`, is proved from actual invertible matrices. The cochain identity
is a conclusion, not an input. The matrix index is explicitly nonempty:
zero-dimensional matrices cannot distinguish scalars.

Existence of the common projective lift, of its coefficient-return
intertwiners, and the Clifford-theory correspondence remain separate tasks.
-/

namespace Feit.ProjectiveIntertwiners

open Feit.ProjectiveCochains

variable {Q K : Type*} [Monoid Q] [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- An invertible matrix in a nonzero dimension detects its scalar multiplier. -/
theorem scalar_eq_of_smul_unit_eq (M : (Matrix ι ι K)ˣ) {a b : K}
    (h : a • (M : Matrix ι ι K) = b • (M : Matrix ι ι K)) : a = b := by
  have h' := congrArg (fun X : Matrix ι ι K => X * (↑M⁻¹ : Matrix ι ι K)) h
  simp only [Matrix.smul_mul, Units.mul_inv] at h'
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hd := congrArg (fun X : Matrix ι ι K => X i i) h'
  simpa using hd

/-- The same coefficient-return scalar is used at every quotient element. -/
def HasCoefficientReturn (σ : K ≃+* K) (b : Q → Kˣ)
    (P : Q → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ) : Prop :=
  ∀ q, (T : Matrix ι ι K) * (P q : Matrix ι ι K).map σ =
    (b q : K) • (P q : Matrix ι ι K) * (T : Matrix ι ι K)

/-- Actual coefficient-return intertwiners force `δb = σ(f)/f`.
No multiplicativity of the function `b` is assumed. -/
theorem coboundary_eq_of_coefficient_return
    (f : Q → Q → Kˣ) (b : Q → Kˣ) (σ : K ≃+* K)
    (P : Q → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T) (q r : Q) :
    coboundary b q r = unitAction σ (f q r) / f q r := by
  have hσ := hP.coefficientTwist σ q r
  change (P q : Matrix ι ι K).map σ * (P r : Matrix ι ι K).map σ =
    (unitAction σ (f q r) : K) • (P (q * r) : Matrix ι ι K).map σ at hσ
  have hm :
      ((unitAction σ (f q r) : K) * (b (q * r) : K)) •
          ((P (q * r) : Matrix ι ι K) * (T : Matrix ι ι K)) =
      ((b q : K) * (b r : K) * (f q r : K)) •
          ((P (q * r) : Matrix ι ι K) * (T : Matrix ι ι K)) := by
    calc
      _ = (T : Matrix ι ι K) *
          ((P q : Matrix ι ι K).map σ * (P r : Matrix ι ι K).map σ) := by
        rw [hσ, Matrix.mul_smul, hT (q * r)]
        simp only [Matrix.smul_mul, smul_smul]
      _ = ((b q : K) * (b r : K)) •
          (((P q : Matrix ι ι K) * (P r : Matrix ι ι K)) * (T : Matrix ι ι K)) := by
        rw [← Matrix.mul_assoc, hT q]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
        rw [hT r]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = _ := by
        rw [hP q r, Matrix.smul_mul, smul_smul]
  have hs := scalar_eq_of_smul_unit_eq (P (q * r) * T) hm
  have hu : unitAction σ (f q r) * b (q * r) = b q * b r * f q r := by
    apply Units.ext
    simpa only [Units.val_mul] using hs
  apply (div_eq_iff_eq_mul).mpr
  change b q * b r = (unitAction σ (f q r) / f q r) * b (q * r)
  calc
    b q * b r = (b q * b r * f q r) / f q r := by simp
    _ = (unitAction σ (f q r) * b (q * r)) / f q r := by rw [hu]
    _ = _ := by simp [div_eq_mul_inv, mul_left_comm, mul_comm]

/-- The inverse-factor transport now follows from matrix returns alone. -/
theorem inverse_factor_preserved_of_coefficient_return
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : Q → Q → Kˣ) (b : Q → Kˣ) (σ : K ≃+* K)
    (P : Q → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hT : HasCoefficientReturn σ b P T)
    (B : Q → Matrix κ κ K)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B) :
    HasMatrixFactor (fun q r => (f q r)⁻¹)
      (cochainTwist b (coefficientTwist σ B)) :=
  inverse_factor_preserved f b σ B hB
    (coboundary_eq_of_coefficient_return f b σ P T hP hT)

omit [Monoid Q] [Nonempty ι] in
/-- Coefficient returns also give their literal character-value equations. -/
theorem trace_return_of_coefficient_return
    (b : Q → Kˣ) (σ : K ≃+* K)
    (P : Q → (Matrix ι ι K)ˣ) (T : (Matrix ι ι K)ˣ)
    (hT : HasCoefficientReturn σ b P T) (q : Q) :
    σ (Matrix.trace (P q : Matrix ι ι K)) =
      (b q : K) * Matrix.trace (P q : Matrix ι ι K) :=
  Feit.coefficient_trace_return σ T (b q : K) (P q : Matrix ι ι K) (hT q)

section CommonReturn

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Two projective matrix systems have one factor and one coefficient-return
cochain. The data are literal matrix equations; no character correspondence
or field-equality conclusion is included. -/
structure CommonProjectiveReturn (f : Q → Q → Kˣ) (b : Q → Kˣ)
    (σ : K ≃+* K) (P : Q → (Matrix ι ι K)ˣ)
    (P' : Q → (Matrix κ κ K)ˣ) where
  upper_factor : HasMatrixFactor f (fun q => (P q : Matrix ι ι K))
  lower_factor : HasMatrixFactor f (fun q => (P' q : Matrix κ κ K))
  upperConjugator : (Matrix ι ι K)ˣ
  lowerConjugator : (Matrix κ κ K)ˣ
  upper_return : HasCoefficientReturn σ b P upperConjugator
  lower_return : HasCoefficientReturn σ b P' lowerConjugator

/-- The common cochain follows from either nonzero-dimensional system;
here the upper one provides scalar cancellation. -/
theorem CommonProjectiveReturn.coboundary_eq
    {f : Q → Q → Kˣ} {b : Q → Kˣ} {σ : K ≃+* K}
    {P : Q → (Matrix ι ι K)ˣ} {P' : Q → (Matrix κ κ K)ˣ}
    (h : CommonProjectiveReturn f b σ P P') (q r : Q) :
    coboundary b q r = unitAction σ (f q r) / f q r :=
  coboundary_eq_of_coefficient_return f b σ P h.upperConjugator
    h.upper_factor h.upper_return q r

/-- The very same cochain used by both projective systems transports an
arbitrary inverse-factor multiplicity matrix system. Its dimension is unrestricted. -/
theorem CommonProjectiveReturn.inverse_factor_transport
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    {f : Q → Q → Kˣ} {b : Q → Kˣ} {σ : K ≃+* K}
    {P : Q → (Matrix ι ι K)ˣ} {P' : Q → (Matrix κ κ K)ˣ}
    (h : CommonProjectiveReturn f b σ P P')
    (B : Q → Matrix μ μ K)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B) :
    HasMatrixFactor (fun q r => (f q r)⁻¹)
      (cochainTwist b (coefficientTwist σ B)) :=
  inverse_factor_preserved f b σ B hB h.coboundary_eq

omit [Nonempty ι] in
/-- Both literal matrix traces return by the same scalar cochain. -/
theorem CommonProjectiveReturn.trace_returns
    {f : Q → Q → Kˣ} {b : Q → Kˣ} {σ : K ≃+* K}
    {P : Q → (Matrix ι ι K)ˣ} {P' : Q → (Matrix κ κ K)ˣ}
    (h : CommonProjectiveReturn f b σ P P') (q : Q) :
    (σ (Matrix.trace (P q : Matrix ι ι K)) =
      (b q : K) * Matrix.trace (P q : Matrix ι ι K)) ∧
    (σ (Matrix.trace (P' q : Matrix κ κ K)) =
      (b q : K) * Matrix.trace (P' q : Matrix κ κ K)) :=
  ⟨trace_return_of_coefficient_return b σ P h.upperConjugator h.upper_return q,
   trace_return_of_coefficient_return b σ P' h.lowerConjugator h.lower_return q⟩

end CommonReturn

end Feit.ProjectiveIntertwiners
