import Feit.InvolutionWordLengthR17

/-! Reduced-word consequences of the constructed involution word minimum,
independent of any Coxeter presentation or exchange condition. -/
noncomputable section
namespace Feit.InvolutionReducedWordsR17
open InvolutionWordLengthR17

variable {B W : Type*} [Group W] (s : B → W) (hsq : ∀ i, s i * s i = 1)

include hsq in
theorem wordElement_reverse (word : List B) :
    wordElement s word.reverse = (wordElement s word)⁻¹ :=
  Subtype.ext (wordProd_reverse s hsq word)

theorem length_inv_le (w : generated s) : length s hsq w⁻¹ ≤ length s hsq w := by
  obtain ⟨word, he, hn⟩ := exists_reduced s hsq w
  have h := length_word_le s hsq word.reverse
  rw [wordElement_reverse s hsq, he, List.length_reverse, hn] at h
  exact h

theorem length_inv (w : generated s) : length s hsq w⁻¹ = length s hsq w := by
  apply le_antisymm (length_inv_le s hsq w)
  simpa only [inv_inv] using length_inv_le s hsq w⁻¹

def IsReduced (word : List B) : Prop := length s hsq (wordElement s word) = word.length

theorem reduced_append_parts (a b : List B) (h : IsReduced s hsq (a ++ b)) :
    IsReduced s hsq a ∧ IsReduced s hsq b ∧
      length s hsq (wordElement s a * wordElement s b) =
        length s hsq (wordElement s a) + length s hsq (wordElement s b) := by
  have ha := length_word_le s hsq a
  have hb := length_word_le s hsq b
  have hm := length_mul_le s hsq (wordElement s a) (wordElement s b)
  change length s hsq (wordElement s (a ++ b)) = (a ++ b).length at h
  rw [wordElement_append, List.length_append] at h
  change length s hsq (wordElement s a) = a.length ∧
    length s hsq (wordElement s b) = b.length ∧ _
  omega

theorem reduced_append_iff (a b : List B) : IsReduced s hsq (a ++ b) ↔
    IsReduced s hsq a ∧ IsReduced s hsq b ∧
      length s hsq (wordElement s a * wordElement s b) =
        length s hsq (wordElement s a) + length s hsq (wordElement s b) := by
  constructor
  · exact reduced_append_parts s hsq a b
  · rintro ⟨ha, hb, hm⟩
    change length s hsq (wordElement s (a ++ b)) = (a ++ b).length
    rw [wordElement_append, List.length_append, hm, ha, hb]

theorem reduced_reverse_iff (word : List B) :
    IsReduced s hsq word.reverse ↔ IsReduced s hsq word := by
  unfold IsReduced
  rw [wordElement_reverse s hsq, length_inv, List.length_reverse]

end Feit.InvolutionReducedWordsR17
