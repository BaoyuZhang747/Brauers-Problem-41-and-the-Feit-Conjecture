import Feit.ComponentSourceCondition

/-!
# Nontriviality forced by the proper-subgroup clause

This checks the edge case recorded as REVIEW-001. A matched-pair realization
cannot have a trivial prescribed normal group. In particular, an empty
direct power cannot support the conclusion of the component lemma.
-/

namespace Feit

variable {T : Type*} [Group T] [Subsingleton T]

/-- The strict normal/lower intersection excludes every trivial normal group. -/
theorem no_matchedPairRealization_of_subsingleton
    (θ : OrdinaryIrreducibleCharacter T) (A : Subgroup (MulAut T)) :
    ¬ Nonempty (CyclotomicMatchedPairRealization T θ A) := by
  rintro ⟨P⟩
  have hn : P.normal ≤ P.lower := by
    intro n hn
    have h : (⟨n, hn⟩ : P.normal) = 1 :=
      P.normalEquiv.injective (Subsingleton.elim _ _)
    have he : n = 1 := congrArg Subtype.val h
    rw [he]
    exact P.lower.one_mem
  exact (ne_of_lt P.pair.geometry.lower_proper) (inf_eq_left.mpr hn)

/-- At zero factors the normal group is trivial, so the required proper
intersection is impossible independently of representation choices. -/
theorem no_matchedPairRealization_of_empty_power {S : Type*} [Group S]
    (θ : OrdinaryIrreducibleCharacter (Fin 0 → S))
    (A : Subgroup (MulAut (Fin 0 → S))) :
    ¬ Nonempty (CyclotomicMatchedPairRealization (Fin 0 → S) θ A) :=
  no_matchedPairRealization_of_subsingleton θ A

end Feit
