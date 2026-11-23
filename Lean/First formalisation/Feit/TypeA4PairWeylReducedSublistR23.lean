import Feit.TypeA4PairWeylMinimumLengthR23
import Mathlib.Data.List.Induction

/-! Original simple words shorten by an ordered sublist whenever they are not
minimal. Iteration gives a reduced ordered sublist with the identical product.
The existing minimum and actual root-sign deletion supply every input. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylReducedSublistR23
open TypeA4PairRootDatumR21 TypeA4PairActualWeylR21 TypeA4PairWeylRootSignsR23
open TypeA4PairWeylWordDeletionR23 TypeA4PairWeylMinimumLengthR23
open InvolutionWordLengthR17 InvolutionReducedWordsR17

local notation "H" => generated simpleWeyl
local notation "len" => length simpleWeyl simple_square
local notation "si" => wordElement simpleWeyl

theorem exists_shorter_sublist (word : List (Fin 8))
    (hn : ¬ IsReduced simpleWeyl simple_square word) :
    ∃ shorter : List (Fin 8), shorter.Sublist word ∧ shorter.length < word.length ∧
      si shorter = si word := by
  revert hn
  induction word using List.reverseRecOn with
  | nil =>
    intro hn
    exact (hn (Nat.eq_zero_of_le_zero (length_word_le simpleWeyl simple_square []))).elim
  | append_singleton word i ih =>
    intro hn
    by_cases hred : IsReduced simpleWeyl simple_square word
    · have happ : si (word ++ [i]) = si word * si [i] :=
        wordElement_append simpleWeyl word [i]
      have hneg : ¬ Positive (datum.weylGroupToPerm (rawWeyl word) (basisRoot i)) := by
        intro hp
        have hstep := positive_step_exact (si word) i hp
        apply hn
        change len (si (word ++ [i])) = (word ++ [i]).length
        have he := (congrArg (fun z : H => len z) happ).trans hstep
        change len (si word) = word.length at hred
        exact (he.trans (congrArg (fun m : ℕ => m + 1) hred)).trans
          (List.length_append (as := word) (bs := [i])).symm
      obtain ⟨shorter, hsub, hlen, hprod⟩ :=
        negative_word_delete word (basisRoot i) (positive_simple i) hneg
      refine ⟨shorter, hsub.trans (List.sublist_append_left word [i]), ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · apply Subtype.ext
        change rawWeyl shorter = (si (word ++ [i])).val
        exact (hprod.trans (congrArg₂ (fun a b : datum.weylGroup => a * b) rfl
          ((rootReflection_simple i).trans (simpleElement_val i).symm))).trans
          (congrArg (fun z : H => z.val) happ).symm
    · obtain ⟨shorter, hsub, hlt, he⟩ := ih hred
      refine ⟨shorter ++ [i], hsub.append_right [i], ?_, ?_⟩
      · simpa only [List.length_append, List.length_singleton] using
          Nat.add_lt_add_right hlt 1
      · exact (wordElement_append simpleWeyl shorter [i]).trans
          ((congrArg₂ (fun a b : H => a * b) he rfl).trans
            (wordElement_append simpleWeyl word [i]).symm)

theorem exists_reduced_sublist (word : List (Fin 8)) :
    ∃ reduced : List (Fin 8), reduced.Sublist word ∧
      si reduced = si word ∧ IsReduced simpleWeyl simple_square reduced := by
  suffices ∀ n, ∀ w : List (Fin 8), w.length = n →
      ∃ reduced : List (Fin 8), reduced.Sublist w ∧
        si reduced = si w ∧ IsReduced simpleWeyl simple_square reduced by
    exact this word.length word rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hn
    by_cases hred : IsReduced simpleWeyl simple_square w
    · exact ⟨w, List.Sublist.refl w, rfl, hred⟩
    · obtain ⟨shorter, hsub, hlt, he⟩ := exists_shorter_sublist w hred
      obtain ⟨reduced, hsub', he', hred'⟩ := ih shorter.length (by omega) shorter rfl
      exact ⟨reduced, hsub'.trans hsub, he'.trans he, hred'⟩

end Feit.TypeA4PairWeylReducedSublistR23
