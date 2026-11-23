import Feit.IsotypicStabilizerTraceR2
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Proper normalizers of noncentral p-subgroups

In a finite perfect group with simple central quotient, a normal p-subgroup
has trivial image in that quotient: otherwise the nontrivial perfect quotient
would be a finite p-group and hence nilpotent. Thus every normal p-subgroup
is central. This derives properness of the actual normalizer and the actual
normalizer-character stabilizer from noncentrality, with no properness premise.
Concrete type-A parameters and noncentral unipotent elements remain separate.
-/

noncomputable section

namespace Feit.CentralSimplePSubgroupNormalizerR2

section Group

variable {G : Type*} [Group G] [Finite G] [Group.IsPerfect G]
  [IsSimpleGroup (G ⧸ Subgroup.center G)]
  (p : ℕ) [Fact p.Prime] (U : Subgroup G)

/-- A normal p-subgroup of the actual perfect central extension is central. -/
theorem normal_p_subgroup_le_center [U.Normal] (hU : IsPGroup p U) :
    U ≤ Subgroup.center G := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hnormal : (U.map q).Normal :=
    Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · intro u hu
    have himage : q u ∈ U.map q := ⟨u, hu, rfl⟩
    rw [hbot] at himage
    exact (QuotientGroup.eq_one_iff u).mp himage
  · have hsurj : Function.Surjective (q.comp U.subtype) := by
      intro x
      have hx : x ∈ U.map q := by rw [htop]; trivial
      obtain ⟨u, hu, he⟩ := hx
      exact ⟨⟨u, hu⟩, he⟩
    have hp : IsPGroup p (G ⧸ Subgroup.center G) := hU.of_surjective _ hsurj
    exact (Group.IsPerfect.not_isNilpotent (G ⧸ Subgroup.center G) hp.isNilpotent).elim

/-- Noncentrality of the actual p-subgroup forces its normalizer to be proper. -/
theorem normalizer_lt_top (hU : IsPGroup p U) (hnoncentral : ¬ U ≤ Subgroup.center G) :
    Subgroup.normalizer (U : Set G) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  let : U.Normal := Subgroup.normalizer_eq_top_iff.mp he
  exact hnoncentral (normal_p_subgroup_le_center p U hU)

/-- Every actual subgroup contained in this normalizer is proper. -/
theorem subgroup_lt_top (hU : IsPGroup p U) (hnoncentral : ¬ U ≤ Subgroup.center G)
    (M : Subgroup G) (hM : M ≤ Subgroup.normalizer (U : Set G)) : M < ⊤ :=
  lt_of_le_of_lt hM (normalizer_lt_top p U hU hnoncentral)

end Group

section CharacterStabilizer

variable {G : Type} [Group G] [Finite G] (U : Subgroup G) (η : Irr U)

omit [Finite G] in
/-- Literal containment of the normalizer-character stabilizer used by the
actual selector/isotypic representation. -/
theorem pair_stabilizer_le_normalizer :
    (IsotypicStabilizerTraceR2.inclusion U η).range ≤ Subgroup.normalizer (U : Set G) := by
  rintro _ ⟨y, rfl⟩
  exact y.val.property

variable [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
  (p : ℕ) [Fact p.Prime]

/-- The actual source pair stabilizer is proper for every actual irreducible
character of a noncentral p-subgroup. -/
theorem pair_stabilizer_lt_top (hU : IsPGroup p U) (hnoncentral : ¬ U ≤ Subgroup.center G) :
    (IsotypicStabilizerTraceR2.inclusion U η).range < ⊤ :=
  subgroup_lt_top p U hU hnoncentral _ (pair_stabilizer_le_normalizer U η)

end CharacterStabilizer
end Feit.CentralSimplePSubgroupNormalizerR2
