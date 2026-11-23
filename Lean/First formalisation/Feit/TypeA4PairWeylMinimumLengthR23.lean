import Feit.TypeA4PairWeylWordDeletionR23
import Feit.InvolutionReducedWordsR17

/-! Specialize the existing minimum involution-word length to the original
simple Weyl elements. Actual root signs determine the exact right step, and
inversion gives the left step. No presentation or rank-two diamond is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylMinimumLengthR23
open TypeA4PairRootDatumR21 TypeA4PairActualWeylR21 TypeA4PairWeylRootSignsR23
open TypeA4PairWeylWordDeletionR23 InvolutionWordLengthR17 InvolutionReducedWordsR17

theorem simple_square (i : Fin 8) : simpleWeyl i * simpleWeyl i = 1 :=
  rootReflection_mul_self (basisRoot i)

local notation "H" => generated simpleWeyl
local notation "len" => length simpleWeyl simple_square
local notation "si" => wordElement simpleWeyl

theorem simpleElement_val (i : Fin 8) : (si [i]).val = simpleWeyl i := by
  simp only [wordElement, wordProd, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

theorem simpleElement_mul_self (i : Fin 8) : si [i] * si [i] = 1 := by
  apply Subtype.ext
  change (si [i]).val * (si [i]).val = 1
  rw [simpleElement_val, simple_square]

theorem simpleElement_inv (i : Fin 8) : (si [i])⁻¹ = si [i] :=
  (mul_eq_one_iff_eq_inv.mp (simpleElement_mul_self i)).symm

theorem simple_length_le (i : Fin 8) : len (si [i]) ≤ 1 :=
  length_word_le simpleWeyl simple_square [i]

theorem length_mul_simple_lt_of_not_positive (w : H) (i : Fin 8)
    (hn : ¬ Positive (datum.weylGroupToPerm w.val (basisRoot i))) :
    len (w * si [i]) < len w := by
  obtain ⟨word, hw, hlen⟩ := exists_reduced simpleWeyl simple_square w
  have hword : rawWeyl word = w.val := congrArg Subtype.val hw
  have hnword : ¬ Positive (datum.weylGroupToPerm (rawWeyl word) (basisRoot i)) := by
    rw [hword]
    exact hn
  obtain ⟨shorter, _, hshortlen, hprod⟩ :=
    negative_word_delete word (basisRoot i) (positive_simple i) hnword
  have hshort : si shorter = w * si [i] := by
    apply Subtype.ext
    change rawWeyl shorter = w.val * (si [i]).val
    exact hprod.trans (congrArg₂ (fun a b : datum.weylGroup => a * b) hword
      ((rootReflection_simple i).trans (simpleElement_val i).symm))
  have hbound := length_word_le simpleWeyl simple_square shorter
  rw [hshort] at hbound
  omega

theorem negative_step_exact (w : H) (i : Fin 8)
    (hn : ¬ Positive (datum.weylGroupToPerm w.val (basisRoot i))) :
    len (w * si [i]) + 1 = len w := by
  have hlt := length_mul_simple_lt_of_not_positive w i hn
  have hc : (w * si [i]) * si [i] = w :=
    (mul_assoc w (si [i]) (si [i])).trans
      ((congrArg (fun z : H => w * z) (simpleElement_mul_self i)).trans (mul_one w))
  have hbound : len w ≤ len (w * si [i]) + len (si [i]) :=
    (congrArg (fun z : H => len z) hc).symm.trans_le
      (length_mul_le simpleWeyl simple_square (w * si [i]) (si [i]))
  have hslen := simple_length_le i
  omega

theorem positive_step_exact (w : H) (i : Fin 8)
    (hp : Positive (datum.weylGroupToPerm w.val (basisRoot i))) :
    len (w * si [i]) = len w + 1 := by
  have hn : ¬ Positive (datum.weylGroupToPerm (w * si [i]).val (basisRoot i)) := by
    change ¬ Positive (datum.weylGroupToPerm (w.val * (si [i]).val) (basisRoot i))
    rw [simpleElement_val, map_mul, Equiv.Perm.mul_apply]
    change ¬ Positive (datum.weylGroupToPerm w.val (negRoot (basisRoot i)))
    rw [weyl_negRoot, positive_negRoot_iff]
    exact not_not_intro hp
  have hback := negative_step_exact (w * si [i]) i hn
  have hc : (w * si [i]) * si [i] = w :=
    (mul_assoc w (si [i]) (si [i])).trans
      ((congrArg (fun z : H => w * z) (simpleElement_mul_self i)).trans (mul_one w))
  exact hback.symm.trans (congrArg (fun z : H => len z + 1) hc)

theorem negative_iff_length_mul_simple_lt (w : H) (i : Fin 8) :
    ¬ Positive (datum.weylGroupToPerm w.val (basisRoot i)) ↔ len (w * si [i]) < len w := by
  constructor
  · exact length_mul_simple_lt_of_not_positive w i
  · intro hlt hp
    have hinc := positive_step_exact w i hp
    omega

theorem length_mul_simple (w : H) (i : Fin 8) :
    len (w * si [i]) =
      if Positive (datum.weylGroupToPerm w.val (basisRoot i)) then len w + 1 else len w - 1 := by
  by_cases hp : Positive (datum.weylGroupToPerm w.val (basisRoot i))
  · rw [if_pos hp]
    exact positive_step_exact w i hp
  · rw [if_neg hp]
    have h := negative_step_exact w i hp
    omega

theorem length_mul_simple_dichotomy (w : H) (i : Fin 8) :
    len (w * si [i]) = len w + 1 ∨ len (w * si [i]) + 1 = len w := by
  by_cases hp : Positive (datum.weylGroupToPerm w.val (basisRoot i))
  · exact Or.inl (positive_step_exact w i hp)
  · exact Or.inr (negative_step_exact w i hp)

theorem length_simple_mul_dichotomy (i : Fin 8) (w : H) :
    len (si [i] * w) = len w + 1 ∨ len (si [i] * w) + 1 = len w := by
  have he : (w⁻¹ * si [i])⁻¹ = si [i] * w :=
    (mul_inv_rev (w⁻¹) (si [i])).trans
      (congrArg₂ (fun a b : H => a * b) (simpleElement_inv i) (inv_inv w))
  have hlen : len (si [i] * w) = len (w⁻¹ * si [i]) :=
    (congrArg (fun v : H => len v) he).symm.trans
      (length_inv simpleWeyl simple_square (w⁻¹ * si [i]))
  have hwlen := length_inv simpleWeyl simple_square w
  rcases length_mul_simple_dichotomy w⁻¹ i with h | h
  · exact Or.inl (hlen.trans (h.trans (congrArg (fun m : ℕ => m + 1) hwlen)))
  · exact Or.inr ((congrArg (fun m : ℕ => m + 1) hlen).trans (h.trans hwlen))

end Feit.TypeA4PairWeylMinimumLengthR23
