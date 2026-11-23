import Feit.ReducedWordRootEnumerationR15
import Feit.CarterOriginalBaseFactProposalsR14
import Mathlib.Data.List.OfFn

/-! The literal original reversed-suffix list is the recursively derived
inversion-root list. This proves the original dictionary without taking it,
an inversion cardinality, or a root-subgroup product assertion as an input. -/
noncomputable section
namespace Feit.CarterReducedWordInversionDictionaryR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
  ReducedWordRootEnumerationR15

theorem prefix_values_concat {A B : Type*} (F : List A → A → B) (l : List A) (a : A) :
    (List.ofFn fun j : Fin (l.length + 1) =>
      F ((l ++ [a]).take j.val)
        ((l ++ [a])[j.val]'(by simpa only [List.length_append, List.length_singleton]
          using j.isLt))) =
      (List.ofFn fun j : Fin l.length => F (l.take j.val) (l[j.val])).concat (F l a) := by
  rw [List.ofFn_succ']
  apply congrArg₂ List.concat
  · apply congrArg List.ofFn
    funext j
    simp only [Fin.val_castSucc,
      List.take_append_of_le_length (Nat.le_of_lt j.isLt), List.getElem_append_left j.isLt]
  · simp only [Fin.val_last, List.take_append_length, List.getElem_concat_length rfl]

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem reversedSuffixRoots_cons (i : b.support) (l : List b.support) :
    reversedSuffixRoots C (i :: l) = (reversedSuffixRoots C l).concat
      (C.act (C.coxeter.wordProd l)⁻¹ i) := by
  have h := prefix_values_concat
    (fun (s : List b.support) (a : b.support) => C.act (C.coxeter.wordProd s) a)
    l.reverse i
  simpa only [reversedSuffixRoots, List.length_cons, List.reverse_cons,
    List.length_reverse, Fin.val_cast, List.get_eq_getElem, C.coxeter.wordProd_reverse] using h

theorem reversedSuffixRoots_eq (l : List b.support) :
    reversedSuffixRoots C l = suffixRoots P b C.coxeter C.rootWeyl l := by
  induction l with
  | nil => simp only [reversedSuffixRoots, List.length_nil, List.ofFn_zero, suffixRoots]
  | cons i l ih =>
    rw [reversedSuffixRoots_cons, ih]
    rfl

theorem reducedWordInversionDictionary : ReducedWordInversionDictionary C := by
  intro l hl
  rw [reversedSuffixRoots_eq]
  exact reduced_suffixRoots P b C.coxeter C.rootWeyl C.simple_compat l hl

end Feit.CarterReducedWordInversionDictionaryR15
