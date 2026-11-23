import Feit.CarterGammaHeckeBasisR25
import Feit.CarterGammaLongestReflectionEnumerationR24
import Mathlib.Algebra.Polynomial.Derivative

/-! Differentiate the literal polynomial matrices at one.  Pairing a word
with its reverse gives the right-inversion operator, before any simplicity or
longest-word assumption.  The existing Feit inversion alias is retained. -/
noncomputable section
open scoped Classical
namespace Feit.CoxeterHeckeWordDerivativeR27
open CoxeterHeckePresentationR2

def evaluation {n : ℕ} : Matrix (Fin n) (Fin n) (Polynomial ℂ) →+*
    Module.End ℂ (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Fin n → ℂ)).toRingHom.comp
      (Polynomial.evalRingHom (1 : ℂ)).mapMatrix

def derivativeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  A.map (fun p => Polynomial.evalRingHom (1 : ℂ) (Polynomial.derivative p))

private theorem derivativeMatrix_add {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    derivativeMatrix (A + B) = derivativeMatrix A + derivativeMatrix B := by
  ext i j
  simp [derivativeMatrix]

private theorem derivativeMatrix_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    derivativeMatrix (A * B) =
      derivativeMatrix A * B.map (Polynomial.evalRingHom (1 : ℂ)) +
        A.map (Polynomial.evalRingHom (1 : ℂ)) * derivativeMatrix B := by
  ext i j
  simp only [derivativeMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    map_sum, Polynomial.derivative_mul, map_add, map_mul, Finset.sum_add_distrib]

def derivative {n : ℕ} : Matrix (Fin n) (Fin n) (Polynomial ℂ) →+
    Module.End ℂ (Fin n → ℂ) where
  toFun A := Matrix.toLinAlgEquiv' (derivativeMatrix A)
  map_zero' := by simp [derivativeMatrix]
  map_add' A B := by rw [derivativeMatrix_add, map_add]

theorem derivative_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    derivative (A * B) = derivative A * evaluation B + evaluation A * derivative B := by
  change Matrix.toLinAlgEquiv' (derivativeMatrix (A * B)) = _
  rw [derivativeMatrix_mul, map_add, map_mul, map_mul]
  rfl

theorem derivative_one {n : ℕ} :
    derivative (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) = 0 := by
  have h : derivativeMatrix (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [derivativeMatrix, Matrix.one_apply, hij]
  change Matrix.toLinAlgEquiv' (derivativeMatrix (1 : Matrix (Fin n) (Fin n) (Polynomial ℂ))) = 0
  rw [h, map_zero]

private theorem derivative_sandwich {n : ℕ}
    (U V Z : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (hZ : evaluation Z = 1) :
    derivative (U * Z * V) = derivative (U * V) +
      evaluation U * derivative Z * evaluation V := by
  rw [derivative_mul, derivative_mul, map_mul, hZ, derivative_mul]
  simp only [mul_one, one_mul, add_mul, mul_assoc]
  abel

theorem evaluation_algebraMap {n : ℕ} (p : Polynomial ℂ) :
    evaluation (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p) =
      Polynomial.evalRingHom (1 : ℂ) p • (1 : Module.End ℂ (Fin n → ℂ)) := by
  have h : (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p).map
      (Polynomial.evalRingHom (1 : ℂ)) =
        Polynomial.evalRingHom (1 : ℂ) p • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.smul_apply, hij]
  change Matrix.toLinAlgEquiv' ((algebraMap (Polynomial ℂ)
    (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p).map (Polynomial.evalRingHom (1 : ℂ))) = _
  rw [h, map_smul, map_one]

theorem derivative_algebraMap {n : ℕ} (p : Polynomial ℂ) :
    derivative (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p) =
      Polynomial.evalRingHom (1 : ℂ) (Polynomial.derivative p) •
        (1 : Module.End ℂ (Fin n → ℂ)) := by
  have h : derivativeMatrix
      (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p) =
        Polynomial.evalRingHom (1 : ℂ) (Polynomial.derivative p) •
          (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [derivativeMatrix, Algebra.algebraMap_eq_smul_one, Matrix.one_apply,
        Matrix.smul_apply, hij]
  change Matrix.toLinAlgEquiv' (derivativeMatrix
    (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) p)) = _
  rw [h, map_smul, map_one]

theorem palindrome_derivative {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (a : B → ℕ) {n : ℕ}
    (A : CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M
      (fun i => (Polynomial.X : Polynomial ℂ) ^ a i) →ₐ[Polynomial ℂ]
        Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (Rbar : Representation ℂ W (Fin n → ℂ)) (weight : W → ℕ)
    (hR : ∀ i, Rbar (cs.simple i) = evaluation (A (generator (Polynomial ℂ) M
      (fun j => (Polynomial.X : Polynomial ℂ) ^ a j) i)))
    (hw : ∀ i, weight (cs.simple i) = a i)
    (hc : ∀ w t, weight (w * t * w⁻¹) = weight t) (l : List B) :
    derivative (A (word (generator (Polynomial ℂ) M
      (fun i => (Polynomial.X : Polynomial ℂ) ^ a i)) l.reverse *
        word (generator (Polynomial ℂ) M
          (fun i => (Polynomial.X : Polynomial ℂ) ^ a i)) l)) =
      ((cs.rightInvSeq l).map (fun t => (weight t : ℂ) • (Rbar t + 1))).sum := by
  let q : B → Polynomial ℂ := fun i => Polynomial.X ^ a i
  let g := generator (Polynomial ℂ) M q
  have heval (v : List B) : evaluation (A (word g v)) = Rbar (cs.wordProd v) := by
    induction v with
    | nil => simp only [word_nil, map_one, CoxeterSystem.wordProd_nil]
    | cons i v ih =>
      rw [word_cons, map_mul, map_mul, ← hR i, ih, CoxeterSystem.wordProd_cons, map_mul]
  have hsq (i : B) : derivative (A (g i * g i)) = (a i : ℂ) • (Rbar (cs.simple i) + 1) := by
    have hrel : A (g i * g i) =
        (algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) (q i) - 1) *
          A (g i) + algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) (q i) := by
      have hmapq : A (algebraMap (Polynomial ℂ)
          (CoxeterHeckePresentationR2.Algebra (Polynomial ℂ) M q) (q i)) =
          algebraMap (Polynomial ℂ) (Matrix (Fin n) (Fin n) (Polynomial ℂ)) (q i) :=
        A.commutes (q i)
      simpa only [g, map_mul A, map_add A, map_sub A, map_one A, hmapq] using
        congrArg A (generator_sq (Polynomial ℂ) M q i)
    rw [hrel, map_add, derivative_mul, map_sub, derivative_one,
      derivative_algebraMap, map_sub, evaluation_algebraMap, map_one]
    simp only [q, Polynomial.derivative_X_pow, map_mul, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one,
      sub_zero, one_smul, sub_self, zero_mul, add_zero, smul_mul_assoc, one_mul,
      ← hR i, ← smul_add]
    have hRi : evaluation (A (g i)) = Rbar (cs.simple i) := (hR i).symm
    exact congrArg (fun z : Module.End ℂ (Fin n → ℂ) => (a i : ℂ) • (z + 1)) hRi
  have heval_sq (i : B) : evaluation (A (g i * g i)) = 1 := by
    rw [map_mul, map_mul, ← hR i, ← map_mul]
    simp
  change derivative (A (word g l.reverse * word g l)) = _
  induction l with
  | nil => simp only [List.reverse_nil, word_nil, mul_one, map_one, derivative_one,
      CoxeterSystem.rightInvSeq_nil, List.map_nil, List.sum_nil]
  | cons i l ih =>
    have hword : word g (i :: l).reverse * word g (i :: l) =
        word g l.reverse * (g i * g i) * word g l := by
      simp only [List.reverse_cons, word, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    have hstep : derivative (A (word g (i :: l).reverse * word g (i :: l))) =
        derivative (A (word g l.reverse * word g l)) +
          (a i : ℂ) • (Rbar ((cs.wordProd l)⁻¹ * cs.simple i * cs.wordProd l) + 1) := by
      calc
        derivative (A (word g (i :: l).reverse * word g (i :: l))) =
            derivative (A (word g l.reverse) * A (g i * g i) * A (word g l)) := by
          simp only [hword, map_mul A]
        _ = derivative (A (word g l.reverse) * A (word g l)) +
            evaluation (A (word g l.reverse)) *
              ((a i : ℂ) • (Rbar (cs.simple i) + 1)) * evaluation (A (word g l)) := by
          rw [derivative_sandwich _ _ _ (heval_sq i), hsq]
        _ = derivative (A (word g l.reverse * word g l)) +
            (a i : ℂ) • (Rbar ((cs.wordProd l)⁻¹ * cs.simple i * cs.wordProd l) + 1) := by
          rw [map_mul A]
          congr 1
          rw [heval, heval, CoxeterSystem.wordProd_reverse]
          simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
            one_mul, ← map_mul, inv_mul_cancel, map_one, smul_add]
    have hweight : weight ((cs.wordProd l)⁻¹ * cs.simple i * cs.wordProd l) = a i := by
      simpa only [inv_inv, hw] using hc (cs.wordProd l)⁻¹ (cs.simple i)
    rw [hstep, ih]
    simp only [CoxeterSystem.rightInvSeq, List.map_cons, List.sum_cons, hweight]
    exact add_comm _ _

end Feit.CoxeterHeckeWordDerivativeR27
