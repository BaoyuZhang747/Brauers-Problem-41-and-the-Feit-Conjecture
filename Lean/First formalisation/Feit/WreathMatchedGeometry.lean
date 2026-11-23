import Feit.MatchedPairs
import Feit.WreathBaseIndex
import Feit.WreathScalarQuotient

/-!
# Matched subgroup geometry for wreath products and central quotients

The normal base, coordinatewise factorization, centralizer containment and
proper lower intersection are proved from genuine matched subgroup geometry.
The quotient constructor uses the proved perfect-subgroup centralizer theorem;
it does not assume that a quotient introduces no new centralizer elements.

These are the group-geometric clauses of round-08 `red:components`. They do
not supply the tensor representations, their characters, or common returns.
-/

noncomputable section

namespace Feit

namespace MatchedPairGeometry

variable {Ω : Type*} [Group Ω] {N H : Subgroup Ω}

/-- The proper lower intersection forces the normal subgroup to be nontrivial. -/
theorem normal_ne_bot (P : MatchedPairGeometry N H) : N ≠ ⊥ := by
  intro hN
  have hp := P.lower_proper
  simp [hN] at hp

/-- The supplement index is the actual index of its intersection in `N`. -/
theorem supplement_index_eq (P : MatchedPairGeometry N H) :
    H.index = (N ⊓ H).relIndex N := by
  have hi := index_comap_eq_of_factor N.subtype H P.factor
  rw [Subgroup.inf_relIndex_left, Subgroup.relIndex, Subgroup.subgroupOf]
  exact hi.symm

/-- Geometry survives quotienting by a normal subgroup contained in the
lower group and centralizing the perfect normal group. The exact quotient
centralizer is derived, and properness is reflected through the quotient. -/
theorem quotientOfCentralizingKernel (P : MatchedPairGeometry N H) [Group.IsPerfect N]
    (W : Subgroup Ω) [W.Normal] (hWH : W ≤ H)
    (hWC : W ≤ Subgroup.centralizer (N : Set Ω)) :
    MatchedPairGeometry (N.map (QuotientGroup.mk' W)) (H.map (QuotientGroup.mk' W)) where
  normal := P.normal.map (QuotientGroup.mk' W) (QuotientGroup.mk'_surjective W)
  centralizer_le := by
    rw [centralizer_quotient_eq_map_of_perfect N W hWC]
    exact Subgroup.map_mono P.centralizer_le
  factor := by
    intro x
    obtain ⟨ω, rfl⟩ := QuotientGroup.mk'_surjective W x
    obtain ⟨n, h, he⟩ := P.factor ω
    refine ⟨⟨QuotientGroup.mk' W n, ⟨n, n.property, rfl⟩⟩,
      ⟨QuotientGroup.mk' W h, ⟨h, h.property, rfl⟩⟩, ?_⟩
    rw [he, map_mul]
  lower_proper := by
    apply lt_of_le_of_ne inf_le_left
    intro he
    have hm : N.map (QuotientGroup.mk' W) ≤ H.map (QuotientGroup.mk' W) :=
      inf_eq_left.mp he
    have hn : N ≤ H := by
      have hh := Subgroup.map_le_map_iff.mp hm
      simpa only [QuotientGroup.ker_mk', sup_of_le_left hWH] using hh
    exact (ne_of_lt P.lower_proper) (inf_eq_left.mpr hn)

/-- The actual lower-intersection index is unchanged by a contained
centralizing quotient kernel. -/
theorem quotient_lower_index (P : MatchedPairGeometry N H) [Group.IsPerfect N]
    (W : Subgroup Ω) [W.Normal] (hWH : W ≤ H)
    (hWC : W ≤ Subgroup.centralizer (N : Set Ω)) :
    ((N.map (QuotientGroup.mk' W)) ⊓ (H.map (QuotientGroup.mk' W))).relIndex
        (N.map (QuotientGroup.mk' W)) = (N ⊓ H).relIndex N := by
  rw [← (P.quotientOfCentralizingKernel W hWH hWC).supplement_index_eq,
    ← P.supplement_index_eq]
  exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective W) (by simpa using hWH)

end MatchedPairGeometry

namespace PermutationWreathProduct

variable {Ω A I : Type*} [Group Ω] [Group A]
  (a : A →* Equiv.Perm I) (N H : Subgroup Ω)

/-- Coordinatewise normality proves normality of the actual embedded base. -/
theorem baseSubgroup_normal [hN : N.Normal] : (baseSubgroup (rho := a) N).Normal where
  conj_mem := by
    intro n hn g
    obtain ⟨hr, hl⟩ := (mem_baseSubgroup_iff N n).mp hn
    apply (mem_baseSubgroup_iff N _).mpr
    constructor
    · simp [hr]
    · intro i
      simpa [hr, mul_assoc] using hN.conj_mem
        (n.left (a g.right⁻¹ i)) (hl (a g.right⁻¹ i)) (g.left (a g.right⁻¹ i))

/-- The entire wreath group factors through the normal base and the lower
coefficient subgroup, using the original factorization at every coordinate. -/
theorem matched_base_factor (P : MatchedPairGeometry N H)
    (x : PermutationWreathProduct Ω a) :
    ∃ n : baseSubgroup (rho := a) N, ∃ h : coefficientSubgroup (rho := a) H,
      x = (n : PermutationWreathProduct Ω a) * (h : PermutationWreathProduct Ω a) := by
  choose n h hn using fun i => P.factor (x.left i)
  refine ⟨⟨baseEmbedding (fun i => (n (a x.right⁻¹ i) : Ω)),
    (baseEmbedding_mem_baseSubgroup N _).mpr (fun i => (n _).property)⟩,
    ⟨⟨fun i => (h i : Ω), x.right⟩, fun i => (h i).property⟩, ?_⟩
  apply PermutationWreathProduct.ext
  · funext i
    change x.left i = (n (a x.right⁻¹ (a x.right i)) : Ω) * (h i : Ω)
    have hi : a x.right⁻¹ (a x.right i) = i := by
      rw [map_inv]
      exact (a x.right).symm_apply_apply i
    rw [hi]
    exact hn i
  · simp

/-- A nonempty coordinate set detects the original proper lower intersection. -/
theorem matched_base_lower_proper [Nonempty I] (P : MatchedPairGeometry N H) :
    baseSubgroup (rho := a) N ⊓ coefficientSubgroup H < baseSubgroup N := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply ne_of_lt P.lower_proper
  apply le_antisymm inf_le_left
  intro n hn
  refine ⟨hn, ?_⟩
  have hb : baseEmbedding (rho := a) (fun _ : I => n) ∈ baseSubgroup N :=
    (baseEmbedding_mem_baseSubgroup N _).mpr (fun _ => hn)
  have hp : baseEmbedding (rho := a) (fun _ : I => n) ∈
      baseSubgroup N ⊓ coefficientSubgroup H := by rw [he]; exact hb
  exact hp.2 (Classical.choice inferInstance)

/-- The actual matched subgroup geometry on the wreath product. Even a
nonfaithful permutation action suffices for this containment-level statement. -/
theorem matchedGeometry [Nonempty I] (P : MatchedPairGeometry N H) :
    MatchedPairGeometry (baseSubgroup (rho := a) N) (coefficientSubgroup H) where
  normal := by
    let : N.Normal := P.normal
    exact baseSubgroup_normal a N
  centralizer_le := by
    intro x hx i
    exact P.centralizer_le (centralizer_base_coordinates hx i)
  factor := matched_base_factor a N H P
  lower_proper := matched_base_lower_proper a N H P

/-- Faithfulness gives the exact displayed centralizer equality. The
nontriviality hypothesis is derived from matched properness. -/
theorem matched_centralizer_eq (P : MatchedPairGeometry N H) (ha : Function.Injective a) :
    Subgroup.centralizer (baseSubgroup (rho := a) N : Set (PermutationWreathProduct Ω a)) =
      baseSubgroup (rho := a) (Subgroup.centralizer (N : Set Ω)) :=
  centralizer_baseSubgroup N P.normal_ne_bot ha

/-- The lower-intersection index before the quotient is exactly the power
of the original lower-intersection index. -/
theorem matched_lower_index [Fintype I] [Nonempty I] (P : MatchedPairGeometry N H) :
    (baseSubgroup (rho := a) N ⊓ coefficientSubgroup H).relIndex (baseSubgroup N) =
      ((N ⊓ H).relIndex N) ^ Fintype.card I := by
  rw [← (matchedGeometry a N H P).supplement_index_eq,
    coefficientSubgroup_index_eq_pow, P.supplement_index_eq]

/-- Matched geometry after an actual normal quotient kernel contained in
the base/lower intersection and centralizing the perfect base. -/
theorem matchedQuotientGeometry [Fintype I] [Nonempty I] [Group.IsPerfect N]
    (P : MatchedPairGeometry N H)
    (W : Subgroup (PermutationWreathProduct Ω a)) [W.Normal]
    (hW : W ≤ baseSubgroup (rho := a) N ⊓ coefficientSubgroup H)
    (hWC : W ≤ Subgroup.centralizer (baseSubgroup (rho := a) N : Set (PermutationWreathProduct Ω a))) :
    MatchedPairGeometry ((baseSubgroup (rho := a) N).map (QuotientGroup.mk' W))
      ((coefficientSubgroup H).map (QuotientGroup.mk' W)) := by
  let : Group.IsPerfect (baseSubgroup (rho := a) N) := wreathBaseSubgroup_isPerfect a N
  exact (matchedGeometry a N H P).quotientOfCentralizingKernel W (hW.trans inf_le_right) hWC

/-- The exact centralizer after quotienting, with no quotient-centralizer
equality supplied as an assumption. -/
theorem matched_quotient_centralizer [Fintype I] [Group.IsPerfect N]
    (P : MatchedPairGeometry N H) (ha : Function.Injective a)
    (W : Subgroup (PermutationWreathProduct Ω a)) [W.Normal]
    (hWC : W ≤ Subgroup.centralizer (baseSubgroup (rho := a) N : Set (PermutationWreathProduct Ω a))) :
    Subgroup.centralizer ((baseSubgroup (rho := a) N).map (QuotientGroup.mk' W) :
        Set (PermutationWreathProduct Ω a ⧸ W)) =
      (baseSubgroup (rho := a) (Subgroup.centralizer (N : Set Ω))).map (QuotientGroup.mk' W) := by
  let : Group.IsPerfect (baseSubgroup (rho := a) N) := wreathBaseSubgroup_isPerfect a N
  rw [centralizer_quotient_eq_map_of_perfect _ W hWC, matched_centralizer_eq a N H P ha]

/-- The quotient preserves the derived power index of the proper lower
intersection. No numeric invariant is supplied as input. -/
theorem matched_quotient_lower_index [Fintype I] [Nonempty I] [Group.IsPerfect N]
    (P : MatchedPairGeometry N H)
    (W : Subgroup (PermutationWreathProduct Ω a)) [W.Normal]
    (hW : W ≤ baseSubgroup (rho := a) N ⊓ coefficientSubgroup H)
    (hWC : W ≤ Subgroup.centralizer (baseSubgroup (rho := a) N : Set (PermutationWreathProduct Ω a))) :
    (((baseSubgroup (rho := a) N).map (QuotientGroup.mk' W)) ⊓
        ((coefficientSubgroup H).map (QuotientGroup.mk' W))).relIndex
        ((baseSubgroup N).map (QuotientGroup.mk' W)) =
      ((N ⊓ H).relIndex N) ^ Fintype.card I := by
  let : Group.IsPerfect (baseSubgroup (rho := a) N) := wreathBaseSubgroup_isPerfect a N
  rw [(matchedGeometry a N H P).quotient_lower_index W (hW.trans inf_le_right) hWC,
    matched_lower_index a N H P]

end PermutationWreathProduct
end Feit
