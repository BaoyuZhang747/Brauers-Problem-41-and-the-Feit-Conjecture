import Feit.FiniteAdditiveCharacterFieldR2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Automorphism compatibility of the actual trace additive character.
The matrix endpoints prove covariance of the actual trace pairing. The generic
pairing endpoint only transports an explicitly supplied covariance identity;
it never assumes the desired character invariance. All characteristics,
including two, are retained. -/

noncomputable section
namespace Feit.TraceAdditiveCharacterTransportR2
open FiniteAdditiveCharacterFieldR2

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
  [Algebra (ZMod p) F]

/-- Actual prime-field algebra automorphisms preserve the finite-field trace character. -/
theorem traceCharacter_algEquiv (σ : F ≃ₐ[ZMod p] F) (x : F) :
    traceCharacter p F (σ x) = traceCharacter p F x := by
  change primeCharacter p (Algebra.trace (ZMod p) F (σ x)) = _
  rw [Algebra.trace_eq_of_algEquiv]
  rfl

/-- The same statement in the unit-valued central-character convention. -/
theorem traceLinearCharacter_algEquiv (σ : F ≃ₐ[ZMod p] F) (x : F) :
    traceLinearCharacter p F (Multiplicative.ofAdd (σ x)) =
      traceLinearCharacter p F (Multiplicative.ofAdd x) := by
  apply Units.ext
  exact traceCharacter_algEquiv p F σ x

/-- Invariance under the actual field Frobenius, as a literal power identity. -/
theorem traceCharacter_frobenius [Finite F] (x : F) :
    traceCharacter p F (x ^ p) = traceCharacter p F x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    traceCharacter_algEquiv p F (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) x

/-- Every nonnegative power of field Frobenius preserves the same fixed character. -/
theorem traceCharacter_frobenius_pow [Finite F] (a : ℕ) (x : F) :
    traceCharacter p F (x ^ (p ^ a)) = traceCharacter p F x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, traceCharacter_frobenius, ih]

/-- Transport for an actual F-valued pairing and actual simultaneous maps. -/
theorem pairing_transport {D X : Type*} (B : D → X → F)
    (σ : F ≃ₐ[ZMod p] F) (dmap : D → D) (xmap : X → X)
    (hB : ∀ d x, B (dmap d) (xmap x) = σ (B d x)) (d : D) (x : X) :
    traceCharacter p F (B (dmap d) (xmap x)) = traceCharacter p F (B d x) := by
  rw [hB, traceCharacter_algEquiv]

section Matrix
variable {n : Type*} [Fintype n]

/-- The literal matrix trace pairing, with no normalization or extra field trace. -/
def matrixPairing (D X : Matrix n n F) : F := Matrix.trace (D * X)

theorem matrixPairing_coefficients (σ : F ≃ₐ[ZMod p] F) (D X : Matrix n n F) :
    matrixPairing F (D.map σ) (X.map σ) = σ (matrixPairing F D X) := by
  rw [matrixPairing, matrixPairing, ← Matrix.map_mul, AddMonoidHom.map_trace]

/-- Simultaneous conjugation preserves the actual matrix trace pairing. -/
theorem matrixPairing_conjugate [DecidableEq n] (g : (Matrix n n F)ˣ) (D X : Matrix n n F) :
    matrixPairing F ((g : Matrix n n F) * D * (↑(g⁻¹) : Matrix n n F))
      ((g : Matrix n n F) * X * (↑(g⁻¹) : Matrix n n F)) = matrixPairing F D X := by
  unfold matrixPairing
  calc
    Matrix.trace (((g : Matrix n n F) * D * (↑(g⁻¹) : Matrix n n F)) * ((g : Matrix n n F) * X * (↑(g⁻¹) : Matrix n n F))) =
        Matrix.trace ((g : Matrix n n F) * (D * X) * (↑(g⁻¹) : Matrix n n F)) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = Matrix.trace (D * X) := Matrix.trace_units_conj g (D * X)

/-- The source graph transformation preserves the pairing in every characteristic. -/
theorem matrixPairing_graph (D X : Matrix n n F) :
    matrixPairing F (-D.transpose) (-X.transpose) = matrixPairing F D X := by
  simp only [matrixPairing, neg_mul_neg, Matrix.trace_transpose_mul]

theorem matrixCharacter_coefficients (σ : F ≃ₐ[ZMod p] F) (D X : Matrix n n F) :
    traceCharacter p F (matrixPairing F (D.map σ) (X.map σ)) =
      traceCharacter p F (matrixPairing F D X) := by
  rw [matrixPairing_coefficients p, traceCharacter_algEquiv]

theorem matrixCharacter_conjugate [DecidableEq n] (g : (Matrix n n F)ˣ) (D X : Matrix n n F) :
    traceCharacter p F (matrixPairing F ((g : Matrix n n F) * D * (↑(g⁻¹) : Matrix n n F)) ((g : Matrix n n F) * X * (↑(g⁻¹) : Matrix n n F))) =
      traceCharacter p F (matrixPairing F D X) := by
  rw [matrixPairing_conjugate]

theorem matrixCharacter_graph (D X : Matrix n n F) :
    traceCharacter p F (matrixPairing F (-D.transpose) (-X.transpose)) =
      traceCharacter p F (matrixPairing F D X) := by
  rw [matrixPairing_graph]

/-- The stabilizer of D therefore preserves the actual character on matrix coordinates. -/
theorem matrixCharacter_conjugate_of_fixed [DecidableEq n] (g : (Matrix n n F)ˣ)
    (D X : Matrix n n F) (hD : (g : Matrix n n F) * D * (↑(g⁻¹) : Matrix n n F) = D) :
    traceCharacter p F (matrixPairing F D ((g : Matrix n n F) * X * (↑(g⁻¹) : Matrix n n F))) =
      traceCharacter p F (matrixPairing F D X) := by
  simpa only [hD] using matrixCharacter_conjugate p F g D X

end Matrix
end Feit.TraceAdditiveCharacterTransportR2
