import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Matrix.Basic

/-!
# Scalar cochains and inverse projective factors

Source: pinned round-08 final-release-e `parts/reduction.tex`, the factor-set
construction and equation `red:cochain`. Scalars are nonzero field elements, represented
by units. A cochain is a function, with no multiplicativity assumption.

The main theorem checks the matrix calculation: if B has factor f⁻¹ and
δb = σ(f)/f, then b B^σ again has factor f⁻¹. Construction of the common lift,
derivation of this cochain equation from the matched-pair intertwiners, and the
Clifford-theory parametrisation are separate, still open obligations.
-/

namespace Feit.ProjectiveCochains

variable {Q K : Type*} [Monoid Q] [Field K]

/-- The literal scalar two-cocycle identity (trivial action on coefficients). -/
def IsTwoCocycle (f : Q → Q → Kˣ) : Prop :=
  ∀ q r s, f q r * f (q * r) s = f r s * f q (r * s)

/-- Normalization is separate from the cocycle identity. -/
def IsNormalized (f : Q → Q → Kˣ) : Prop :=
  (∀ q, f 1 q = 1) ∧ (∀ q, f q 1 = 1)

/-- The coboundary convention in equation `red:cochain`. -/
def coboundary (b : Q → Kˣ) (q r : Q) : Kˣ :=
  b q * b r / b (q * r)

/-- The field automorphism acts on actual field units. -/
def unitAction (σ : K ≃+* K) : Kˣ ≃* Kˣ :=
  Units.mapEquiv σ.toMulEquiv

@[simp] theorem coe_unitAction (σ : K ≃+* K) (a : Kˣ) :
    (unitAction σ a : K) = σ (a : K) := rfl

theorem coboundary_isTwoCocycle (b : Q → Kˣ) : IsTwoCocycle (coboundary b) := by
  intro q r s
  simp [coboundary, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem coboundary_isNormalized (b : Q → Kˣ) (h : b 1 = 1) :
    IsNormalized (coboundary b) := by
  constructor <;> intro q <;> simp [coboundary, h]

theorem IsTwoCocycle.map {f : Q → Q → Kˣ} (hf : IsTwoCocycle f)
    (σ : K ≃+* K) : IsTwoCocycle (fun q r => unitAction σ (f q r)) := by
  intro q r s
  simpa only [map_mul] using congrArg (unitAction σ) (hf q r s)

theorem IsTwoCocycle.inv {f : Q → Q → Kˣ} (hf : IsTwoCocycle f) :
    IsTwoCocycle (fun q r => (f q r)⁻¹) := by
  intro q r s
  simpa only [mul_inv] using congrArg Inv.inv (hf q r s)

/-- The scalar cancellation needed for the inverse-factor orientation. -/
theorem inverse_factor_cancellation (f : Q → Q → Kˣ) (b : Q → Kˣ)
    (σ : K ≃+* K)
    (h : ∀ q r, coboundary b q r = unitAction σ (f q r) / f q r)
    (q r : Q) :
    b q * b r * (unitAction σ (f q r))⁻¹ = (f q r)⁻¹ * b (q * r) := by
  have hb := (div_eq_iff_eq_mul).mp (h q r)
  change b q * b r = (unitAction σ (f q r) / f q r) * b (q * r) at hb
  rw [hb]
  simp [div_eq_mul_inv, mul_assoc, mul_comm]

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual matrix multiplication with a scalar factor. This predicate does not
assert invertibility, irreducibility, or a Clifford correspondence. -/
def HasMatrixFactor (f : Q → Q → Kˣ) (B : Q → Matrix ι ι K) : Prop :=
  ∀ q r, B q * B r = (f q r : K) • B (q * r)

/-- Apply a field automorphism to every matrix entry. -/
def coefficientTwist (σ : K ≃+* K) (B : Q → Matrix ι ι K)
    (q : Q) : Matrix ι ι K := (B q).map σ

/-- Multiply each matrix by the indicated nonzero scalar cochain. -/
def cochainTwist (b : Q → Kˣ) (B : Q → Matrix ι ι K)
    (q : Q) : Matrix ι ι K := (b q : K) • B q

/-- Coefficient twisting preserves invertibility of every projective matrix. -/
theorem coefficientTwist_isUnit (σ : K ≃+* K) (B : Q → Matrix ι ι K)
    (hB : ∀ q, IsUnit (B q)) (q : Q) : IsUnit (coefficientTwist σ B q) :=
  (hB q).map σ.toRingHom.mapMatrix

/-- A unit-valued cochain also preserves invertibility. -/
theorem cochainTwist_isUnit (b : Q → Kˣ) (B : Q → Matrix ι ι K)
    (hB : ∀ q, IsUnit (B q)) (q : Q) : IsUnit (cochainTwist b B q) := by
  have hs : IsUnit ((b q : K) • (1 : Matrix ι ι K)) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (b q).isUnit.map (algebraMap K (Matrix ι ι K))
  simpa only [Matrix.smul_mul, one_mul, cochainTwist] using hs.mul (hB q)

theorem HasMatrixFactor.coefficientTwist {f : Q → Q → Kˣ}
    {B : Q → Matrix ι ι K} (hB : HasMatrixFactor f B) (σ : K ≃+* K) :
    HasMatrixFactor (fun q r => unitAction σ (f q r)) (coefficientTwist σ B) := by
  intro q r
  have h := congrArg (σ.toRingHom.mapMatrix) (hB q r)
  simp only [map_mul, RingHom.mapMatrix_apply] at h
  rw [Matrix.map_smul' σ.toRingHom _ _ (map_mul σ.toRingHom)] at h
  exact h

/-- The calculation following `red:cochain`: the inverse factor is preserved.
The required cochain equation is an explicit input; the conclusion is proved
from matrix multiplication, coefficient mapping, and unit cancellation. -/
theorem inverse_factor_preserved (f : Q → Q → Kˣ) (b : Q → Kˣ)
    (σ : K ≃+* K) (B : Q → Matrix ι ι K)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B)
    (hb : ∀ q r, coboundary b q r = unitAction σ (f q r) / f q r) :
    HasMatrixFactor (fun q r => (f q r)⁻¹)
      (cochainTwist b (coefficientTwist σ B)) := by
  intro q r
  have hσ := hB.coefficientTwist σ q r
  have hs := congrArg (fun u : Kˣ => (u : K))
    (inverse_factor_cancellation f b σ hb q r)
  simp only [Units.val_mul] at hs
  simp only [cochainTwist, Matrix.smul_mul, Matrix.mul_smul, hσ, smul_smul]
  rw [← mul_assoc, ← Units.val_mul, map_inv, Units.val_mul,
    mul_comm (b r : K) (b q : K), hs]

end Matrices

end Feit.ProjectiveCochains
