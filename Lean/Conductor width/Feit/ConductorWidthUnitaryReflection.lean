import Feit.ConductorWidthUnitaryHMatrix
import Feit.ConductorWidthUnitaryScalar

/-! Explicit rank-one unitary transporters in the original identity-Gram
space. The inverse and the Gram equation are calculated from the same
Hermitian pairing; no Witt-extension or unitary transitivity input is used. -/

noncomputable section
open scoped BigOperators
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
open CenteredStandardUnitaryGroupR3

variable (q : ℕ) [Fact q.Prime]

def standardPair (v w : NaturalSpace q) : QuadraticField q :=
  ∑ i : Fin 3, frob q (v i) * w i

theorem standardPair_conj (v w : NaturalSpace q) :
    frob q (standardPair q v w) = standardPair q w v := by
  simp only [standardPair, map_sum, map_mul, frob_frob, mul_comm]

theorem standardPair_sub_left (u v w : NaturalSpace q) :
    standardPair q (u - v) w = standardPair q u w - standardPair q v w := by
  simp only [standardPair, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem standardPair_sub_right (u v w : NaturalSpace q) :
    standardPair q u (v - w) = standardPair q u v - standardPair q u w := by
  simp only [standardPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem standardPair_neg (u v : NaturalSpace q) :
    standardPair q (-u) (-v) = standardPair q u v := by
  simp only [standardPair, Pi.neg_apply, map_neg, neg_mul_neg]

theorem standardPair_difference (v w : NaturalSpace q)
    (hn : standardPair q v v = standardPair q w w) :
    standardPair q (v - w) (v - w) =
      standardPair q (v - w) v + frob q (standardPair q (v - w) v) := by
  rw [standardPair_conj, standardPair_sub_left, standardPair_sub_right,
    standardPair_sub_left, standardPair_sub_right]
  rw [← hn]
  ring

def rankOneMatrix (d : NaturalSpace q) : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  Matrix.vecMulVec d (fun i => frob q (d i))

theorem rankOneMatrix_square (d : NaturalSpace q) :
    rankOneMatrix q d * rankOneMatrix q d = standardPair q d d • rankOneMatrix q d := by
  rw [rankOneMatrix, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rfl

def reflectionMatrix (d : NaturalSpace q) (c : QuadraticField q) :
    Matrix (Fin 3) (Fin 3) (QuadraticField q) := 1 - c⁻¹ • rankOneMatrix q d

theorem reflectionMatrix_mul (d : NaturalSpace q) (c : QuadraticField q) (hc : c ≠ 0)
    (hn : standardPair q d d = c + frob q c) :
    reflectionMatrix q d c * reflectionMatrix q d (frob q c) = 1 := by
  have hf : frob q c ≠ 0 := (map_ne_zero (frob q)).mpr hc
  simp only [reflectionMatrix, mul_sub, sub_mul, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, rankOneMatrix_square, hn]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hc, hf]
  ring

theorem reflectionMatrix_star (d : NaturalSpace q) (c : QuadraticField q) :
    ((reflectionMatrix q d c).map (frob q)).transpose =
      reflectionMatrix q d (frob q c) := by
  ext i j
  simp [reflectionMatrix, rankOneMatrix, Matrix.vecMulVec_apply, Matrix.one_apply,
    map_sub, map_inv₀, map_mul, frob_frob, eq_comm, mul_comm, -sigma_apply]

def reflectionUnit (d : NaturalSpace q) (c : QuadraticField q) (hc : c ≠ 0)
    (hn : standardPair q d d = c + frob q c) :
    (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ where
  val := reflectionMatrix q d c
  inv := reflectionMatrix q d (frob q c)
  val_inv := reflectionMatrix_mul q d c hc hn
  inv_val := by
    have he : standardPair q d d = frob q c + frob q (frob q c) := by
      rw [frob_frob, add_comm]
      exact hn
    simpa only [frob_frob] using
      reflectionMatrix_mul q d (frob q c) ((map_ne_zero (frob q)).mpr hc) he

def reflectionElement (d : NaturalSpace q) (c : QuadraticField q) (hc : c ≠ 0)
    (hn : standardPair q d d = c + frob q c) : GU3 q :=
  ⟨reflectionUnit q d c hc hn, (mem_standardGU (ZMod q) (QuadraticField q)
    (quadratic_degree q) 3 _).mpr (by
      change ((reflectionMatrix q d c).map (frob q)).transpose * reflectionMatrix q d c = 1
      rw [reflectionMatrix_star]
      exact (reflectionUnit q d c hc hn).inv_val)⟩

theorem reflectionMatrix_apply (d v : NaturalSpace q) (c : QuadraticField q) :
    (reflectionMatrix q d c).mulVec v = v - (c⁻¹ * standardPair q d v) • d := by
  rw [reflectionMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rankOneMatrix,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, standardPair]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem reflectionElement_moves (v w : NaturalSpace q)
    (hn : standardPair q v v = standardPair q w w)
    (hc : standardPair q (v - w) v ≠ 0) :
    operator q (reflectionElement q (v - w) (standardPair q (v - w) v) hc
      (standardPair_difference q v w hn)) v = w := by
  change (reflectionMatrix q (v - w) (standardPair q (v - w) v)).mulVec v = w
  rw [reflectionMatrix_apply, inv_mul_cancel₀ hc, one_smul]
  exact sub_sub_cancel _ _

end Feit.ConductorWidthUnitaryHeisenberg
