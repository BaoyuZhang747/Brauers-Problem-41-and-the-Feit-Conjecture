import Feit.ProjectiveIntertwiners
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RepresentationTheory.Character

/-!
# Cocycle identities and cancellation of tensor factors

The actual projective matrix multiplication law forces the two-cocycle
identity by associativity and cancellation in nonzero dimension. Opposite
factors cancel in a Kronecker tensor product; normalized systems therefore
give a genuine representation with the product trace character.

This proves the algebraic tensor step of round-08 `red:compositum`, not the
Clifford-theory irreducibility or parametrisation statements.
-/

namespace Feit.ProjectiveTensor

open Feit.ProjectiveCochains Feit.ProjectiveIntertwiners
open scoped Kronecker

variable {Q K : Type*} [Monoid Q] [Field K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Cocycle

variable [Nonempty ι]

/-- Associativity of actual invertible matrices forces the scalar cocycle law. -/
theorem isTwoCocycle_of_matrix_factor
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K))) :
    IsTwoCocycle f := by
  intro q r s
  have hm :
      ((f q r : K) * (f (q * r) s : K)) • (P ((q * r) * s) : Matrix ι ι K) =
      ((f r s : K) * (f q (r * s) : K)) • (P ((q * r) * s) : Matrix ι ι K) := by
    calc
      _ = ((P q : Matrix ι ι K) * (P r : Matrix ι ι K)) * (P s : Matrix ι ι K) := by
        rw [hP q r, Matrix.smul_mul, hP (q * r) s, smul_smul]
      _ = (P q : Matrix ι ι K) * ((P r : Matrix ι ι K) * (P s : Matrix ι ι K)) :=
        Matrix.mul_assoc _ _ _
      _ = _ := by
        rw [hP r s, Matrix.mul_smul, hP q (r * s), smul_smul]
        rw [mul_assoc q r s]
  apply Units.ext
  simpa only [Units.val_mul] using scalar_eq_of_smul_unit_eq (P ((q * r) * s)) hm

/-- A normalized projective matrix system has a normalized factor. -/
theorem isNormalized_of_matrix_factor
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K))) (h1 : P 1 = 1) :
    IsNormalized f := by
  constructor
  · intro q
    have hm : (f 1 q : K) • (P q : Matrix ι ι K) = (1 : K) • (P q : Matrix ι ι K) := by
      simpa [h1] using (hP 1 q).symm
    apply Units.ext
    simpa using scalar_eq_of_smul_unit_eq (P q) hm
  · intro q
    have hm : (f q 1 : K) • (P q : Matrix ι ι K) = (1 : K) • (P q : Matrix ι ι K) := by
      simpa [h1] using (hP q 1).symm
    apply Units.ext
    simpa using scalar_eq_of_smul_unit_eq (P q) hm

end Cocycle

omit [DecidableEq ι] [DecidableEq κ] in
/-- Opposite scalar factors cancel in the actual Kronecker product. -/
theorem kronecker_mul_of_inverse_factors
    (f : Q → Q → Kˣ) (P : Q → Matrix ι ι K) (B : Q → Matrix κ κ K)
    (hP : HasMatrixFactor f P)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B) (q r : Q) :
    (P q ⊗ₖ B q) * (P r ⊗ₖ B r) = P (q * r) ⊗ₖ B (q * r) := by
  rw [← Matrix.mul_kronecker_mul, hP q r, hB q r,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The Kronecker matrices form a monoid homomorphism after explicit normalization.
Its multiplication proof is the preceding factor-cancellation theorem. -/
def tensorMatrixHom
    (f : Q → Q → Kˣ) (P : Q → Matrix ι ι K) (B : Q → Matrix κ κ K)
    (hP : HasMatrixFactor f P)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B)
    (hP1 : P 1 = 1) (hB1 : B 1 = 1) : Q →* Matrix (ι × κ) (ι × κ) K where
  toFun q := P q ⊗ₖ B q
  map_one' := by rw [hP1, hB1, Matrix.one_kronecker_one]
  map_mul' q r := (kronecker_mul_of_inverse_factors f P B hP hB q r).symm

/-- An actual representation on the tensor coordinate space. No multiplication
law of the resulting representation is assumed. -/
noncomputable def tensorRepresentation
    (f : Q → Q → Kˣ) (P : Q → Matrix ι ι K) (B : Q → Matrix κ κ K)
    (hP : HasMatrixFactor f P)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B)
    (hP1 : P 1 = 1) (hB1 : B 1 = 1) : Representation K Q ((ι × κ) → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (tensorMatrixHom f P B hP hB hP1 hB1)

/-- The character of the constructed representation is the product of the
two matrix traces, for every multiplicity dimension. -/
theorem tensorRepresentation_character
    (f : Q → Q → Kˣ) (P : Q → Matrix ι ι K) (B : Q → Matrix κ κ K)
    (hP : HasMatrixFactor f P)
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) B)
    (hP1 : P 1 = 1) (hB1 : B 1 = 1) (q : Q) :
    (tensorRepresentation f P B hP hB hP1 hB1).character q =
      Matrix.trace (P q) * Matrix.trace (B q) := by
  change LinearMap.trace K _ (Matrix.toLin' (P q ⊗ₖ B q)) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_kronecker]

/-- The tensor of two actual invertible matrices is invertible. -/
def kroneckerUnit (A : (Matrix ι ι K)ˣ) (B : (Matrix κ κ K)ˣ) :
    (Matrix (ι × κ) (ι × κ) K)ˣ where
  val := (A : Matrix ι ι K) ⊗ₖ (B : Matrix κ κ K)
  inv := (↑A⁻¹ : Matrix ι ι K) ⊗ₖ (↑B⁻¹ : Matrix κ κ K)
  val_inv := by rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv,
    Matrix.one_kronecker_one]
  inv_val := by rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul,
    Matrix.one_kronecker_one]

/-- For unit-valued systems no separate normalization hypotheses are needed:
ordinary tensor multiplication and invertibility force the identity law. -/
def tensorUnitHom
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ) (B : Q → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))) :
    Q →* (Matrix (ι × κ) (ι × κ) K)ˣ where
  toFun q := kroneckerUnit (P q) (B q)
  map_one' := by
    have he : kroneckerUnit (P 1) (B 1) * kroneckerUnit (P 1) (B 1) =
        kroneckerUnit (P 1) (B 1) * 1 := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_one, mul_one, kroneckerUnit, one_mul] using
        kronecker_mul_of_inverse_factors f (fun q => (P q : Matrix ι ι K))
          (fun q => (B q : Matrix κ κ K)) hP hB 1 1
    exact mul_left_cancel he
  map_mul' q r := by
    apply Units.ext
    exact (kronecker_mul_of_inverse_factors f (fun q => (P q : Matrix ι ι K))
      (fun q => (B q : Matrix κ κ K)) hP hB q r).symm

/-- A genuine representation built directly from inverse-factor unit-valued
projective systems, without an assumed tensor multiplication or identity law. -/
noncomputable def tensorRepresentationOfUnits
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ) (B : Q → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))) :
    Representation K Q ((ι × κ) → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (tensorUnitHom f P B hP hB))

/-- The actual representation constructed from unit-valued systems has the
product trace character. -/
theorem tensorRepresentationOfUnits_character
    (f : Q → Q → Kˣ) (P : Q → (Matrix ι ι K)ˣ) (B : Q → (Matrix κ κ K)ˣ)
    (hP : HasMatrixFactor f (fun q => (P q : Matrix ι ι K)))
    (hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K)))
    (q : Q) :
    (tensorRepresentationOfUnits f P B hP hB).character q =
      Matrix.trace (P q : Matrix ι ι K) * Matrix.trace (B q : Matrix κ κ K) := by
  change LinearMap.trace K _ (Matrix.toLin' ((P q : Matrix ι ι K) ⊗ₖ
    (B q : Matrix κ κ K))) = _
  rw [Matrix.trace_toLin'_eq, Matrix.trace_kronecker]

section Pullback

variable {V : Type*} [Monoid V]

omit [DecidableEq ι] in
/-- Inflate a projective matrix system and its factor along an actual homomorphism. -/
theorem matrixFactor_comap (π : V →* Q) (f : Q → Q → Kˣ)
    (B : Q → Matrix ι ι K) (hB : HasMatrixFactor f B) :
    HasMatrixFactor (fun v w => f (π v) (π w)) (fun v => B (π v)) := by
  intro v w
  simpa only [map_mul] using hB (π v) (π w)

/-- The cocycle identity descends through a surjective quotient homomorphism.
The actual projective matrices may live on the larger group. -/
theorem isTwoCocycle_of_comap (π : V →* Q) (hπ : Function.Surjective π)
    (f : Q → Q → Kˣ) (hf : IsTwoCocycle (fun v w => f (π v) (π w))) :
    IsTwoCocycle f := by
  intro q r s
  obtain ⟨v, rfl⟩ := hπ q
  obtain ⟨w, rfl⟩ := hπ r
  obtain ⟨u, rfl⟩ := hπ s
  simpa only [map_mul] using hf v w u

/-- Normalization also descends through the quotient map. -/
theorem isNormalized_of_comap (π : V →* Q) (hπ : Function.Surjective π)
    (f : Q → Q → Kˣ) (hf : IsNormalized (fun v w => f (π v) (π w))) :
    IsNormalized f := by
  constructor
  · intro q
    obtain ⟨v, rfl⟩ := hπ q
    simpa only [map_one] using hf.1 v
  · intro q
    obtain ⟨v, rfl⟩ := hπ q
    simpa only [map_one] using hf.2 v

end Pullback

end Feit.ProjectiveTensor
