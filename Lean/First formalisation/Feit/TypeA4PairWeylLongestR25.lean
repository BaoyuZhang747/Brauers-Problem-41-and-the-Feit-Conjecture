import Feit.TypeA4PairWeylCoxeterSystemR25
import Feit.TypeA4PairWeylInversionCountR23
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Data.List.Induction

/-! The original quarter-turn square is a longest element. The proof compares
the actual minimum word length with the literal positive-root inversion count;
no numerical root count or supplied maximum is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylLongestR25
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeA4PairActualWeylR21
open TypeA4PairQuarterTurnR20 TypeA4PairWeylRootSignsR23
open TypeA4PairWeylMinimumLengthR23 TypeA4PairWeylInversionCountR23
open TypeA4PairWeylCoxeterSystemR25 InvolutionWordLengthR17

local notation "len" => length simpleWeyl simple_square
local notation "si" => wordElement simpleWeyl

theorem minimumLength_word_eq (a : List (Fin 8)) :
    len (si a) = inversionCount (si a).val := by
  induction a using List.reverseRecOn with
  | nil =>
    have hz : inversionSet (1 : datum.weylGroup) = ∅ := by
      ext r
      rw [mem_inversionSet]
      simp only [map_one, Equiv.Perm.one_apply, Finset.notMem_empty, and_not_self]
    change len (1 : generated simpleWeyl) = inversionCount (1 : datum.weylGroup)
    rw [(length_eq_zero_iff simpleWeyl simple_square 1).mpr rfl,
      inversionCount, hz, Finset.card_empty]
  | append_singleton a i ih =>
    rw [wordElement_append]
    change len (si a * si [i]) = inversionCount ((si a).val * (si [i]).val)
    rw [simpleElement_val]
    by_cases hp : Positive (datum.weylGroupToPerm (si a).val (basisRoot i))
    · rw [positive_step_exact (si a) i hp,
        inversionCount_mul_simple_of_positive (si a).val i hp, ih]
    · have hl := negative_step_exact (si a) i hp
      have hc := inversionCount_mul_simple_of_not_positive (si a).val i hp
      omega

theorem minimumLength_eq (w : generated simpleWeyl) :
    len w = inversionCount w.val := by
  obtain ⟨a, rfl⟩ := exists_word simpleWeyl simple_square w
  exact minimumLength_word_eq a

theorem quarterTurnWeyl_sq_root (r : Root) :
    datum.weylGroupToPerm (quarterTurnWeyl ^ 2) r = negRoot r := by
  have hroot (w : datum.weylGroup) :
      (datum.weylGroupToPerm w r).val = weight w r.val :=
    (datum.weylGroup_apply_root w r).symm
  have hw : weight (quarterTurnWeyl ^ 2) r.val = -r.val := by
    rw [map_pow, weight_quarterTurnWeyl, pow_two]
    exact gluedQuarterTurn_twice r.val
  exact Subtype.ext ((hroot (quarterTurnWeyl ^ 2)).trans
    (hw.trans (negRoot_val r).symm))

theorem inversionCount_le_quarterTurnWeyl_sq (w : datum.weylGroup) :
    inversionCount w ≤ inversionCount (quarterTurnWeyl ^ 2) := by
  apply Finset.card_le_card
  intro r hr
  have hp := ((mem_inversionSet w r).mp hr).1
  apply (mem_inversionSet (quarterTurnWeyl ^ 2) r).mpr
  refine ⟨hp, ?_⟩
  rw [quarterTurnWeyl_sq_root, positive_negRoot_iff]
  exact not_not_intro hp

theorem system_wordProd (a : List (Fin 8)) :
    coxeterSystem.wordProd a = (si a).val := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [CoxeterSystem.wordProd_cons, coxeterSystem_simple, ih]
    rfl

theorem system_length_generated (w : generated simpleWeyl) :
    coxeterSystem.length w.val = len w := by
  apply le_antisymm
  · obtain ⟨a, ha, hlen⟩ := exists_reduced simpleWeyl simple_square w
    have h := coxeterSystem.length_wordProd_le a
    rw [system_wordProd, ha, hlen] at h
    exact h
  · obtain ⟨a, hred, ha⟩ := coxeterSystem.exists_isReduced w.val
    have he : si a = w := by
      apply Subtype.ext
      exact (system_wordProd a).symm.trans ha.symm
    have hr := hred.eq
    rw [← ha] at hr
    have h := length_word_le simpleWeyl simple_square a
    rw [he, ← hr] at h
    exact h

theorem system_length_eq_inversionCount (w : datum.weylGroup) :
    coxeterSystem.length w = inversionCount w := by
  obtain ⟨v, rfl⟩ := generatedWeylEquiv.surjective w
  change coxeterSystem.length v.val = inversionCount v.val
  exact (system_length_generated v).trans (minimumLength_eq v)

theorem quarterTurnWeyl_sq_longest (w : datum.weylGroup) :
    coxeterSystem.length w ≤ coxeterSystem.length (quarterTurnWeyl ^ 2) := by
  rw [system_length_eq_inversionCount, system_length_eq_inversionCount]
  exact inversionCount_le_quarterTurnWeyl_sq w

end Feit.TypeA4PairWeylLongestR25
