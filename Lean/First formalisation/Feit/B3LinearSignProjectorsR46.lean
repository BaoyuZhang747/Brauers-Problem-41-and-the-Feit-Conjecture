import Feit.B3LinearCrossedOperatorsR46
import Feit.RationalStandardPrimitiveR18

/-! The literal e*(1+C/t)/2 primitive projector of linear B3 Step1.
The source supplies the original matrix factor, direct two-coset support
decomposition and its independence. Idempotence, nonvanishing and the scalar
corner are derived; primitivity is not a source premise. The normalized
operator c=C/t has square1, obtained from the preceding native calculation.
The second sign is the same construction at -c. Original coefficient and
HL operator dictionaries remain explicit source applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearSignProjectorsR46
open PrimitiveIdempotentR2 StandardMatrixProductCornerR2

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

def projector (e c : A) : A := (2 : K)⁻¹ • (e + e * c)

theorem projector_idempotent (e c : A) (he : IsIdempotentElem e)
    (hc : c * c = 1) (hec : Commute e c) :
    IsIdempotentElem (projector (K := K) e c) := by
  have h1 : e * (e * c) = e * c := by rw [← mul_assoc, he.eq]
  have h2 : (e * c) * e = e * c := by rw [mul_assoc, hec.eq.symm, ← mul_assoc, he.eq]
  have h3 : (e * c) * (e * c) = e := by rw [← mul_assoc, h2, mul_assoc, hc, mul_one]
  have hh : (e + e * c) * (e + e * c) = (2 : K) • (e + e * c) := by
    rw [add_mul, mul_add, mul_add, he.eq, h1, h2, h3, two_smul]
    abel
  change projector (K := K) e c * projector (K := K) e c = projector (K := K) e c
  unfold projector
  rw [smul_mul_smul_comm, hh, smul_smul]
  have hs : ((2 : K)⁻¹ * 2⁻¹) * 2 = 2⁻¹ := by norm_num
  rw [hs]

theorem base_times_projector (e c : A) (he : IsIdempotentElem e) :
    e * projector (K := K) e c = projector (K := K) e c := by
  simp only [projector, mul_smul_comm, mul_add, ← mul_assoc, he.eq]

theorem projector_times_base (e c : A) (he : IsIdempotentElem e)
    (hec : Commute e c) :
    projector (K := K) e c * e = projector (K := K) e c := by
  have h2 : (e * c) * e = e * c := by rw [mul_assoc, hec.eq.symm, ← mul_assoc, he.eq]
  rw [projector, smul_mul_assoc, add_mul, he.eq, h2]

theorem normalized_times_projector (e c : A) (hc : c * c = 1)
    (hec : Commute e c) :
    c * projector (K := K) e c = projector (K := K) e c := by
  have h2 : c * (e * c) = e := by
    rw [← mul_assoc, hec.eq.symm, mul_assoc, hc, mul_one]
  rw [projector, mul_smul_comm, mul_add, hec.eq.symm, h2, add_comm]

theorem sign_sum (e c : A) :
    projector (K := K) e c + projector (K := K) e (-c) = e := by
  have hh : (e + e * c) + (e + e * (-c)) = (2 : K) • e := by
    rw [mul_neg, two_smul]
    abel
  rw [projector, projector, ← smul_add, hh, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]

theorem sign_orthogonal (e c : A) (he : IsIdempotentElem e)
    (hc : c * c = 1) (hec : Commute e c) :
    projector (K := K) e c * projector (K := K) e (-c) = 0 := by
  have h1 : e * (e * c) = e * c := by rw [← mul_assoc, he.eq]
  have h2 : (e * c) * e = e * c := by rw [mul_assoc, hec.eq.symm, ← mul_assoc, he.eq]
  have h3 : (e * c) * (e * c) = e := by rw [← mul_assoc, h2, mul_assoc, hc, mul_one]
  have hh : (e + e * c) * (e - e * c) = 0 := by
    rw [add_mul, mul_sub, mul_sub, he.eq, h1, h2, h3]
    abel
  simp only [projector, mul_neg, ← sub_eq_add_neg, smul_mul_smul_comm, hh, smul_zero]

private theorem primitive_of_compression (e : A) (he : IsIdempotentElem e)
    (hne : e ≠ 0) (hcompress : ∀ x : A, ∃ a : K, e * x * e = a • e) :
    IsPrimitive e := by
  refine ⟨he,hne,?_⟩
  intro p q hp hq hpq hqp hsum
  have hep : e * p = p := by rw [← hsum, add_mul, hp.eq, hqp, add_zero]
  have hpe : p * e = p := by rw [← hsum, mul_add, hp.eq, hpq, add_zero]
  have heq : e * q = q := by rw [← hsum, add_mul, hpq, hq.eq, zero_add]
  have hqe : q * e = q := by rw [← hsum, mul_add, hqp, hq.eq, zero_add]
  obtain ⟨a,ha⟩ := hcompress p
  obtain ⟨b,hb⟩ := hcompress q
  have hp' : p = a • e := by simpa only [hep,hpe] using ha
  have hq' : q = b • e := by simpa only [heq,hqe] using hb
  have hz : (a * b) • e = 0 := by
    calc
      _ = (a • e) * (b • e) := by rw [smul_mul_smul_comm, he.eq]
      _ = p * q := by rw [←hp',←hq']
      _ = 0 := hpq
  rcases mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne) with ha0 | hb0
  · exact Or.inl (by rw [hp',ha0,zero_smul])
  · exact Or.inr (by rw [hq',hb0,zero_smul])

section OriginalMatrixFactor
variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A) (j : n) (c : A)
  (hc : c * c = 1)
  (hcomm : ∀ M, Commute (eta M) c)
  (hspan : ∀ x : A, ∃ M N : Matrix n n K, x = eta M + eta N * c)
  (hindependent : ∀ M N : Matrix n n K, eta M + eta N * c = 0 → M = 0 ∧ N = 0)

def originalProjector : A := projector (K := K) (eta (diagonalUnit j)) c

include hc hcomm in
theorem originalProjector_idempotent : IsIdempotentElem (originalProjector eta j c) :=
  projector_idempotent _ c ((diagonalUnit_idempotent (K := K) j).map eta) hc (hcomm _)

include hindependent in
theorem originalProjector_ne_zero : originalProjector eta j c ≠ 0 := by
  intro hz
  have hzero : eta (diagonalUnit j) + eta (diagonalUnit j) * c = 0 :=
    (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (by norm_num : (2 : K) ≠ 0))
  have hbad := (hindependent (diagonalUnit j) (diagonalUnit j) hzero).1
  have hj := congrArg (fun M : Matrix n n K => M j j) hbad
  simpa [diagonalUnit,Matrix.single] using hj

include hc hcomm hspan in
theorem originalProjector_compress (x : A) :
    ∃ a : K, originalProjector eta j c * x * originalProjector eta j c =
      a • originalProjector eta j c := by
  let e := eta (diagonalUnit j)
  let p := originalProjector eta j c
  have he : IsIdempotentElem e := (diagonalUnit_idempotent (K := K) j).map eta
  have hep : e * p = p := base_times_projector (K := K) e c he
  have hpe : p * e = p := projector_times_base (K := K) e c he (hcomm _)
  have hcp : c * p = p := normalized_times_projector (K := K) e c hc (hcomm _)
  have hp : IsIdempotentElem p := originalProjector_idempotent eta j c hc hcomm
  have hm (M : Matrix n n K) : e * eta M * e = M j j • e := by
    change eta (diagonalUnit j) * eta M * eta (diagonalUnit j) = _
    rw [←map_mul,←map_mul,diagonalUnit_compress,map_smul]
  have hpm (M : Matrix n n K) : p * eta M * p = M j j • p := by
    calc
      _ = (p * e) * eta M * (e * p) := by rw [hpe,hep]
      _ = p * (e * eta M * e) * p := by simp only [mul_assoc]
      _ = p * (M j j • e) * p := by rw [hm]
      _ = M j j • p := by rw [mul_smul_comm,smul_mul_assoc,hpe,hp.eq]
  obtain ⟨M,N,rfl⟩ := hspan x
  refine ⟨M j j + N j j,?_⟩
  have hnc : p * (eta N * c) * p = p * eta N * p := by
    calc
      _ = (p * eta N) * (c * p) := by simp only [mul_assoc]
      _ = _ := by rw [hcp]
  change p * (eta M + eta N * c) * p = (M j j + N j j) • p
  rw [mul_add,add_mul,hpm,hnc,hpm,add_smul]

include hc hcomm hspan hindependent in
theorem originalProjector_primitive : IsPrimitive (originalProjector eta j c) :=
  primitive_of_compression _ (originalProjector_idempotent eta j c hc hcomm)
    (originalProjector_ne_zero eta j c hindependent)
    (originalProjector_compress eta j c hc hcomm hspan)

end OriginalMatrixFactor
end Feit.B3LinearSignProjectorsR46
