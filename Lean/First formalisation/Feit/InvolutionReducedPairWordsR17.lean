import Feit.InvolutionReducedWordsR17
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Data.List.Induction

/-! Reduced words supported on two involutions are literal alternating words.
This is only a consequence of the actual word minimum, with no presentation,
exchange axiom or two-generator minimality premise. -/
noncomputable section
namespace Feit.InvolutionReducedPairWordsR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17

variable {B W : Type*} [Group W] (s : B → W) (hsq : ∀ i, s i * s i = 1)

theorem not_reduced_double (i : B) : ¬ IsReduced s hsq [i, i] := by
  intro h
  have he : wordElement s [i, i] = 1 := by
    apply Subtype.ext
    simpa [wordElement, wordProd] using hsq i
  change length s hsq (wordElement s [i, i]) = 2 at h
  rw [he, (length_eq_zero_iff s hsq 1).mpr rfl] at h
  omega

theorem reduced_append_singleton_eq_alternating
    (q r : B) (word : List B)
    (hmem : ∀ i ∈ word, i = q ∨ i = r)
    (hred : IsReduced s hsq (word ++ [r])) :
    word ++ [r] = CoxeterSystem.alternatingWord q r (word.length + 1) := by
  induction word using List.reverseRecOn generalizing q r with
  | nil => simp [CoxeterSystem.alternatingWord]
  | append_singleton word i ih =>
    rcases hmem i (by simp) with hi | hi
    · subst i
      have hp : IsReduced s hsq (word ++ [q]) :=
        (reduced_append_parts s hsq (word ++ [q]) [r] hred).1
      have hm : ∀ i ∈ word, i = r ∨ i = q := by
        intro i hi
        exact (hmem i (by simp [hi])).symm
      have he := ih r q hm hp
      simpa only [List.length_append, List.length_singleton,
        CoxeterSystem.alternatingWord_succ, List.concat_eq_append] using
        congrArg (fun v : List B => v ++ [r]) he
    · subst i
      have hd : IsReduced s hsq [r, r] :=
        (reduced_append_parts s hsq word [r, r]
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hred)).2.1
      exact (not_reduced_double s hsq r hd).elim

theorem reduced_pair_eq_alternating
    (q r : B) (word : List B)
    (hmem : ∀ i ∈ word, i = q ∨ i = r) (hred : IsReduced s hsq word) :
    word = CoxeterSystem.alternatingWord q r word.length ∨
      word = CoxeterSystem.alternatingWord r q word.length := by
  induction word using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton word i ih =>
    rcases hmem i (by simp) with hi | hi
    · subst i
      apply Or.inr
      have hm : ∀ j ∈ word, j = r ∨ j = q := by
        intro j hj
        exact (hmem j (by simp [hj])).symm
      simpa only [List.length_append, List.length_singleton] using
        reduced_append_singleton_eq_alternating s hsq r q word hm hred
    · subst i
      apply Or.inl
      have hm : ∀ j ∈ word, j = q ∨ j = r := by
        intro j hj
        exact hmem j (by simp [hj])
      simpa only [List.length_append, List.length_singleton] using
        reduced_append_singleton_eq_alternating s hsq q r word hm hred


end Feit.InvolutionReducedPairWordsR17
