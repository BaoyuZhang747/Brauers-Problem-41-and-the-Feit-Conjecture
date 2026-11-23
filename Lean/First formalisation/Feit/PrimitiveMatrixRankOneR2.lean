import Feit.PrimitiveIdempotentR2
import Feit.MatrixProductConstituentRangesR2
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-! A primitive idempotent in a genuine product of matrix algebras has an
explicit rank-one relation. It is proved by constructing a nonzero actual
sub-idempotent from one nonzero matrix entry, not supplied as a rank premise. -/

noncomputable section
namespace Feit.PrimitiveMatrixRankOneR2
open StandardMatrixProductCornerR2 MatrixProductConstituentRangesR2 PrimitiveIdempotentR2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

omit [Fintype ι] in
/-- Compression by a literal, possibly off-diagonal matrix unit. -/
theorem matrixUnit_sandwich (i : ι) (a b : n i) (x : MatrixProduct (K := K) n) :
    matrixUnit n i b a * x * matrixUnit n i b a = x i a b • matrixUnit n i b a := by
  funext c
  by_cases hc : c = i
  · subst c
    simp [matrixUnit, Matrix.single_mul_mul_single, Matrix.smul_single]
  · simp [matrixUnit, hc]

omit [Fintype ι] in
/-- The selected entry of the rank-one compression is its nonzero square. -/
theorem compression_entry (e : MatrixProduct (K := K) n) (i : ι) (a b : n i) :
    (e * matrixUnit n i b a * e : MatrixProduct (K := K) n) i a b =
      e i a b * e i a b := by
  simp [matrixUnit, Matrix.mul_apply, Matrix.single, ite_and]

omit [Fintype ι] in
/-- Every nonzero entry of a primitive idempotent gives its actual rank-one
factorization. The normalized compression is a nonzero sub-idempotent. -/
theorem primitive_rank_one (e : MatrixProduct (K := K) n) (he : IsPrimitive e)
    (i : ι) (a b : n i) (hc : e i a b ≠ 0) :
    e = (e i a b)⁻¹ • (e * matrixUnit n i b a * e) := by
  let u := matrixUnit (K := K) n i b a
  let c := e i a b
  let p := c⁻¹ • (e * u * e)
  have hcore : (e * u * e) * (e * u * e) = c • (e * u * e) := by
    calc
      _ = e * u * (e * e) * u * e := by noncomm_ring
      _ = e * (u * e * u) * e := by rw [he.idempotent.eq]; noncomm_ring
      _ = e * (c • u) * e := by rw [matrixUnit_sandwich]
      _ = c • (e * u * e) := by simp only [mul_smul_comm, smul_mul_assoc]
  have hp : IsIdempotentElem p := by
    change p * p = p
    dsimp [p]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hcore, smul_smul]
    congr 1
    dsimp [c]
    field_simp
  have hep : e * p = p := by
    dsimp [p]
    rw [mul_smul_comm]
    congr 1
    calc
      e * (e * u * e) = (e * e) * u * e := by noncomm_ring
      _ = e * u * e := by rw [he.idempotent.eq]
  have hpe : p * e = p := by
    dsimp [p]
    rw [smul_mul_assoc]
    congr 1
    calc
      e * u * e * e = e * u * (e * e) := by noncomm_ring
      _ = e * u * e := by rw [he.idempotent.eq]
  have hne : p ≠ 0 := by
    intro hz
    have hx := congrArg (fun x : MatrixProduct (K := K) n => x i a b) hz
    change c⁻¹ * ((e * u * e) i a b) = 0 at hx
    rw [compression_entry] at hx
    have hval : c⁻¹ * (e i a b * e i a b) = e i a b := by
      dsimp [c]
      field_simp
    exact hc (hval.symm.trans hx)
  exact he.eq_of_subidempotent p hp hep hpe hne

omit [Fintype ι] in
/-- A primitive idempotent supplies a concrete nonzero factor/entry and the
proved rank-one relation at that entry. -/
theorem exists_rank_one (e : MatrixProduct (K := K) n) (he : IsPrimitive e) :
    ∃ i, ∃ a b : n i, e i a b ≠ 0 ∧
      e = (e i a b)⁻¹ • (e * matrixUnit n i b a * e) := by
  have hn : ∃ i, ∃ a b : n i, e i a b ≠ 0 := by
    by_contra h
    push Not at h
    apply he.ne_zero
    funext i a b
    exact h i a b
  obtain ⟨i, a, b, hc⟩ := hn
  exact ⟨i, a, b, hc, primitive_rank_one n e he i a b hc⟩

end Feit.PrimitiveMatrixRankOneR2
