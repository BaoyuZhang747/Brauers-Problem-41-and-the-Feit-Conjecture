import Feit.PrimitiveIdempotentR2
import Feit.RationalMatrixBaseChangeR2

/-! Literal coordinate idempotents are genuinely primitive. The proof uses
the existing matrix compression calculation, then transports the actual
predicate through the supplied rational splitting. No splitting is asserted. -/

noncomputable section
namespace Feit.RationalStandardPrimitiveR18
open StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2 PrimitiveIdempotentR2

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem standard_primitive (i : ι) (j : n i) :
    IsPrimitive (standardIdempotent (K := K) n i j) := by
  let E := standardIdempotent (K := K) n i j
  have hE : IsIdempotentElem E := standardIdempotent_idempotent n i j
  have hnE : E ≠ 0 := standardIdempotent_ne_zero n i j
  refine ⟨hE, hnE, ?_⟩
  intro p q hp hq hpq hqp hsum
  change p + q = E at hsum
  have hep : E * p = p := by rw [← hsum, add_mul, hp.eq, hqp, add_zero]
  have hpe : p * E = p := by rw [← hsum, mul_add, hp.eq, hpq, add_zero]
  have heq : E * q = q := by rw [← hsum, add_mul, hpq, hq.eq, zero_add]
  have hqe : q * E = q := by rw [← hsum, mul_add, hqp, hq.eq, zero_add]
  have hp' : p = p i j j • E := by
    calc
      p = E * p * E := by rw [hep, hpe]
      _ = p i j j • E := standardIdempotent_compress n i j p
  have hq' : q = q i j j • E := by
    calc
      q = E * q * E := by rw [heq, hqe]
      _ = q i j j • E := standardIdempotent_compress n i j q
  have hz : (p i j j * q i j j) • E = 0 := by
    calc
      (p i j j * q i j j) • E = (p i j j • E) * (q i j j • E) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hE.eq, mul_comm]
      _ = p * q := by rw [← hp', ← hq']
      _ = 0 := hpq
  rcases mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hnE) with hp0 | hq0
  · left
    rw [hp', hp0, zero_smul]
  · right
    rw [hq', hq0, zero_smul]

variable {A : Type*} [Ring A] [Algebra ℚ A]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)

theorem rational_primitive (i : ι) (j : n i) :
    IsPrimitive (rationalIdempotent n eA i j) :=
  (standard_primitive (K := ℚ) n i j).mapRingEquiv eA.symm.toRingEquiv

theorem rational_factor_ne_zero (i : ι) (j : n i) :
    eA (rationalIdempotent n eA i j) i ≠ 0 := by
  intro h
  have hz := congrArg (fun M : Matrix (n i) (n i) ℚ => M j j) h
  simpa [rationalIdempotent, standardIdempotent, diagonalUnit, Matrix.single] using hz

end Feit.RationalStandardPrimitiveR18
