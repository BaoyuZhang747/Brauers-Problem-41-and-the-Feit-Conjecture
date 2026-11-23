import Feit.ReducedWordEvaluationR17

/-! Arbitrary-word evaluation from reduced-word invariance and the actual
one-step length dichotomy. Target generators are involutions; this concerns
group-presentation recognition, not the normalized Hecke operators. -/
noncomputable section
namespace Feit.InvolutionWordEvaluationR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17 ReducedWordEvaluationR17

variable {B W V : Type*} [Group W] [Monoid V]
  (s : B → W) (hsq : ∀ i, s i * s i = 1) (t : B → V)
  (ht : ∀ i, t i * t i = 1)
  (hdiamond : BraidPrefixDiamond s hsq t)
  (hstep : ∀ (i : B) (w : generated s),
    length s hsq (wordElement s [i] * w) = length s hsq w + 1 ∨
    length s hsq (wordElement s [i] * w) + 1 = length s hsq w)

include ht hdiamond hstep in
theorem eval_eq_of_reduced_right (a b : List B)
    (hb : IsReduced s hsq b) (he : wordElement s a = wordElement s b) :
    eval t a = eval t b := by
  induction a generalizing b with
  | nil =>
    have hz : length s hsq (wordElement s b) = 0 := by
      rw [← he]
      exact Nat.eq_zero_of_le_zero (length_word_le s hsq [])
    have hnil : b = [] := List.length_eq_zero_iff.mp (hb.symm.trans hz)
    subst b
    rfl
  | cons i a ih =>
    have hcons (j : B) (l : List B) :
        wordElement s (j :: l) = wordElement s [j] * wordElement s l :=
      wordElement_append s [j] l
    rcases hstep i (wordElement s a) with hinc | hdec
    · obtain ⟨c, hc, hcl⟩ := exists_reduced s hsq (wordElement s a)
      have hrc : IsReduced s hsq c := by
        change length s hsq (wordElement s c) = c.length
        rw [hc, hcl]
      have hric : IsReduced s hsq (i :: c) := by
        change length s hsq (wordElement s (i :: c)) = (i :: c).length
        rw [hcons, hc, hinc, List.length_cons, hcl]
      have hec : wordElement s (i :: c) = wordElement s b := by
        rw [hcons, hc, ← hcons]
        exact he
      calc
        eval t (i :: a) = t i * eval t c := by
          rw [eval_cons, ih c hrc hc.symm]
        _ = eval t (i :: c) := (eval_cons t i c).symm
        _ = eval t b := eval_eq_of_reduced s hsq t hdiamond (i :: c) b hric hb hec
    · obtain ⟨c, hc, hcl⟩ :=
        exists_reduced s hsq (wordElement s [i] * wordElement s a)
      have hsi : wordElement s [i] * wordElement s [i] = 1 := by
        apply Subtype.ext
        simpa [wordElement, wordProd] using hsq i
      have hec : wordElement s (i :: c) = wordElement s a := by
        rw [hcons, hc, ← mul_assoc, hsi, one_mul]
      have hric : IsReduced s hsq (i :: c) := by
        change length s hsq (wordElement s (i :: c)) = (i :: c).length
        rw [hec, List.length_cons, hcl]
        exact hdec.symm
      have hrc : IsReduced s hsq c := by
        change length s hsq (wordElement s c) = c.length
        rw [hc, hcl]
      have hcb : wordElement s c = wordElement s b := by
        rw [hc, ← hcons]
        exact he
      calc
        eval t (i :: a) = t i * eval t (i :: c) := by
          rw [eval_cons, ih (i :: c) hric hec.symm]
        _ = eval t c := by rw [eval_cons, ← mul_assoc, ht i, one_mul]
        _ = eval t b := eval_eq_of_reduced s hsq t hdiamond c b hrc hb hcb

include ht hdiamond hstep in
theorem eval_eq_of_wordElement_eq (a b : List B)
    (he : wordElement s a = wordElement s b) : eval t a = eval t b := by
  obtain ⟨c, hc, hcl⟩ := exists_reduced s hsq (wordElement s a)
  have hrc : IsReduced s hsq c := by
    change length s hsq (wordElement s c) = c.length
    rw [hc, hcl]
  exact (eval_eq_of_reduced_right s hsq t ht hdiamond hstep a c hrc hc.symm).trans
    (eval_eq_of_reduced_right s hsq t ht hdiamond hstep b c hrc
      (he.symm.trans hc.symm)).symm

end Feit.InvolutionWordEvaluationR17
