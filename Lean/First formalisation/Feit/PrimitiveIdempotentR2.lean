import Mathlib.RingTheory.Idempotents

/-! Genuine primitive idempotents, defined by absence of an orthogonal
decomposition into two nonzero idempotents. No centrality, scalar-corner,
rank, or representation-theoretic conclusion is included in the definition. -/

namespace Feit.PrimitiveIdempotentR2

structure IsPrimitive {A : Type*} [Ring A] (e : A) : Prop where
  idempotent : IsIdempotentElem e
  ne_zero : e ≠ 0
  indecomposable : ∀ p q : A, IsIdempotentElem p → IsIdempotentElem q →
    p * q = 0 → q * p = 0 → p + q = e → p = 0 ∨ q = 0

variable {A B : Type*} [Ring A] [Ring B] {e : A}

/-- A nonzero sub-idempotent of a primitive idempotent is the whole element. -/
theorem IsPrimitive.eq_of_subidempotent (he : IsPrimitive e) (p : A)
    (hp : IsIdempotentElem p) (hep : e * p = p) (hpe : p * e = p)
    (hne : p ≠ 0) : e = p := by
  have hq : IsIdempotentElem (e - p) := by
    change (e - p) * (e - p) = e - p
    rw [mul_sub, sub_mul, sub_mul, he.idempotent.eq, hep, hpe, hp.eq]
    simp
  have hpq : p * (e - p) = 0 := by rw [mul_sub, hpe, hp.eq, sub_self]
  have hqp : (e - p) * p = 0 := by rw [sub_mul, hep, hp.eq, sub_self]
  have hsum : p + (e - p) = e := by abel
  rcases he.indecomposable p (e - p) hp hq hpq hqp hsum with h | h
  · exact (hne h).elim
  · exact sub_eq_zero.mp h

/-- Primitivity transports through genuine ring equivalences. -/
theorem IsPrimitive.mapRingEquiv (he : IsPrimitive e) (φ : A ≃+* B) :
    IsPrimitive (φ e) where
  idempotent := he.idempotent.map φ
  ne_zero := fun h => he.ne_zero (φ.injective (h.trans φ.map_zero.symm))
  indecomposable := by
    intro p q hp hq hpq hqp hsum
    have hp' := hp.map φ.symm
    have hq' := hq.map φ.symm
    have hpq' : φ.symm p * φ.symm q = 0 := by rw [← map_mul, hpq, map_zero]
    have hqp' : φ.symm q * φ.symm p = 0 := by rw [← map_mul, hqp, map_zero]
    have hsum' : φ.symm p + φ.symm q = e := by rw [← map_add, hsum, φ.symm_apply_apply]
    rcases he.indecomposable _ _ hp' hq' hpq' hqp' hsum' with h | h
    · left
      simpa only [φ.apply_symm_apply, map_zero] using congrArg φ h
    · right
      simpa only [φ.apply_symm_apply, map_zero] using congrArg φ h

end Feit.PrimitiveIdempotentR2
