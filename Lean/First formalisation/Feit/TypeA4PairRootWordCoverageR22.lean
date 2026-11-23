import Feit.TypeA4PairRationalRootBaseR21
import Feit.TypeA4PairRationalRootReducedR21
import Feit.TypeA4PairRootFiniteR21
import Feit.TypeA4PairQuarterTurnReflectionWordR20

/-! Every original norm-two root is represented by a word in the original
eight integral simple reflections. The induction uses the actual rational
base, whose root index and reflection permutation are the same integral
ones. No word, alternative root model or matrix-root parametrization is
supplied. Different words are not asserted to define the same subgroup. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootWordCoverageR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open TypeA4PairRationalRootPairingR21 TypeA4PairRationalRootBaseR21
open TypeA4PairQuarterTurnReflectionWordR20

theorem rational_reflectionPerm_basisRoot_val (i : Fin 8) (r : Root) :
    (pairing.reflectionPerm (basisRoot i) r).val = simpleReflection i r.val := rfl

theorem rational_reflectionPerm_self_val (r : Root) :
    (pairing.reflectionPerm r r).val = -r.val := by
  change reflection r.val r.val = -r.val
  exact reflection_self r.val r.property

theorem wordAction_append_singleton (w : List (Fin 8)) (i : Fin 8) :
    wordAction (w ++ [i]) = simpleReflection i * wordAction w := by
  simp [wordAction, List.reverse_append, List.map_append, List.prod_append]

theorem exists_signed_word_basisRoot (r : Root) :
    ∃ w : List (Fin 8), ∃ i : Fin 8,
      r.val = wordAction w (basisRoot i).val ∨
      r.val = -wordAction w (basisRoot i).val := by
  letI : Finite Root := TypeA4PairRootFiniteR21.finite_root
  letI : pairing.IsCrystallographic := ⟨TypeA4PairRationalRootSystemR21.pairing_integer⟩
  letI : pairing.IsReduced := TypeA4PairRationalRootReducedR21.isReduced
  apply base.induction_reflect r
  · intro s hs
    obtain ⟨w, i, hi⟩ := hs
    refine ⟨w, i, ?_⟩
    rw [rational_reflectionPerm_self_val]
    rcases hi with hi | hi
    · exact Or.inr (congrArg Neg.neg hi)
    · exact Or.inl (by rw [hi, neg_neg])
  · intro s hs
    have hs' : s ∈ Set.range basisRoot := by
      rw [← support_coe]
      exact hs
    obtain ⟨i, rfl⟩ := hs'
    exact ⟨[], i, Or.inl rfl⟩
  · intro s t hs ht
    have ht' : t ∈ Set.range basisRoot := by
      rw [← support_coe]
      exact ht
    obtain ⟨i, rfl⟩ := ht'
    obtain ⟨w, j, hj⟩ := hs
    refine ⟨w ++ [i], j, ?_⟩
    rw [rational_reflectionPerm_basisRoot_val, wordAction_append_singleton,
      LinearEquiv.mul_apply]
    rcases hj with hj | hj
    · exact Or.inl (congrArg (simpleReflection i) hj)
    · exact Or.inr (by rw [hj, map_neg])

theorem exists_word_basisRoot (r : Root) :
    ∃ w : List (Fin 8), ∃ i : Fin 8, r.val = wordAction w (basisRoot i).val := by
  obtain ⟨w, i, hi | hi⟩ := exists_signed_word_basisRoot r
  · exact ⟨w, i, hi⟩
  · refine ⟨i :: w, i, ?_⟩
    have hneg : simpleReflection i (basisRoot i).val = -(basisRoot i).val :=
      reflection_self (basisRoot i).val (basisRoot i).property
    rw [wordAction_cons, LinearEquiv.mul_apply, hneg, map_neg]
    exact hi

end Feit.TypeA4PairRootWordCoverageR22
