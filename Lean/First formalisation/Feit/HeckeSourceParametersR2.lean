import Feit.HeckeCoxeterBasisConsequencesR2

/-! The actual scalar parameter assignments of the source type A and B
presentations satisfy every braid relation. Consequently their scalar
evaluators are constructed without an additional compatibility premise.
These calculations impose no positivity or generic-parameter restriction.
-/

noncomputable section
namespace Feit.HeckeSourceParametersR2
open CoxeterHeckePresentationR2 HeckeCoxeterBasisConsequencesR2

variable {R : Type*} [CommRing R]

theorem word_constant {ι : Type*} (q : R) (ω : List ι) :
    word (fun _ : ι => q) ω = q ^ ω.length := by
  induction ω with
  | nil => simp
  | cons i ω ih => simp [ih, pow_succ, mul_comm]

theorem scalar_braid_constant {ι : Type*} (M : CoxeterMatrix ι) (q : R) (i j : ι) :
    word (fun _ : ι => q) (CoxeterSystem.braidWord M i j) =
      word (fun _ : ι => q) (CoxeterSystem.braidWord M j i) := by
  rw [word_constant, word_constant]
  simp only [CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
  rw [M.symmetric i j]

theorem typeB_scalar_braid (n : ℕ) (q Q : R) (i j : Fin n) :
    word (typeBParameters R n q Q) (CoxeterSystem.braidWord (sourceBMatrix n) i j) =
      word (typeBParameters R n q Q) (CoxeterSystem.braidWord (sourceBMatrix n) j i) := by
  unfold CoxeterSystem.braidWord
  rw [(sourceBMatrix n).symmetric j i, sourceBMatrix_apply]
  split_ifs with hij hfour hthree
  · subst j
    rfl
  · simp [CoxeterSystem.alternatingWord, word, mul_comm, mul_left_comm]
  · have hi : i.val ≠ 0 := by
      intro hi
      apply hfour
      omega
    have hj : j.val ≠ 0 := by
      intro hj
      apply hfour
      omega
    simp [CoxeterSystem.alternatingWord, word, typeBParameters, hi, hj]
  · simp [CoxeterSystem.alternatingWord, word, mul_comm]

def typeAEvaluator (n : ℕ) (q : R) : TypeA R n q →ₐ[R] R :=
  parameterEvaluator (fun _ => q) (scalar_braid_constant (CoxeterMatrix.A (n - 1)) q)

def typeBEvaluator (n : ℕ) (q Q : R) : TypeB R n q Q →ₐ[R] R :=
  parameterEvaluator (typeBParameters R n q Q) (typeB_scalar_braid n q Q)

@[simp] theorem typeAEvaluator_generator (n : ℕ) (q : R) (i : Fin (n - 1)) :
    typeAEvaluator n q (generator R (CoxeterMatrix.A (n - 1)) (fun _ => q) i) = q := by
  simp [typeAEvaluator]

@[simp] theorem typeBEvaluator_generator (n : ℕ) (q Q : R) (i : Fin n) :
    typeBEvaluator n q Q (generator R (sourceBMatrix n) (typeBParameters R n q Q) i) =
      if i.val = 0 then Q else q := by
  simp [typeBEvaluator, typeBParameters]

end Feit.HeckeSourceParametersR2

