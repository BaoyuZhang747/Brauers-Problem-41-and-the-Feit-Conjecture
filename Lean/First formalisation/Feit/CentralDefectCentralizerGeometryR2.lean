import Feit.CentralDefectProperNormalizerR2
import Feit.OuterActions
import Mathlib.GroupTheory.PGroup

/-!
# Centralizer and outer-action geometry for central two-defect

These are group-theoretic precursors in round08 `central_defect.tex`, lines
81–98. The centralizer of a normal subgroup is a p-group when its intersection
with the subgroup, namely the embedded center, and the ambient quotient are
p-groups. Its actual quotient embedding is constructed below.

For `E = TD`, centralization by `D` makes every induced automorphism inner.
A nontrivial actual outer-action quotient therefore supplies the noncentrality
needed by the proper-normalizer argument. Finiteness, perfectness, and block
theory are not needed until the final properness corollary uses perfectness.
This module does not construct the source's defect group or block character.
-/

namespace Feit.CentralDefectCentralizerGeometryR2

variable {E : Type*} [Group E]

/-- The actual intersection of `T` with its ambient centralizer is the
center of `T`, embedded by the subgroup inclusion. -/
theorem inf_centralizer_eq_map_center (T : Subgroup E) :
    T ⊓ Subgroup.centralizer (T : Set E) = (Subgroup.center T).map T.subtype := by
  ext x
  constructor
  · rintro ⟨hxT, hxC⟩
    refine ⟨⟨x, hxT⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro t
    exact Subtype.ext (hxC t t.property)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.property, ?_⟩
    intro t ht
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨t, ht⟩)

/-- Restriction of the original quotient map to the actual centralizer. -/
def centralizerProjection (T : Subgroup E) [T.Normal] :
    Subgroup.centralizer (T : Set E) →* E ⧸ T :=
  (QuotientGroup.mk' T).domRestrict (Subgroup.centralizer (T : Set E))

theorem centralizerProjection_ker (T : Subgroup E) [T.Normal] :
    (centralizerProjection T).ker = T.subgroupOf (Subgroup.centralizer (T : Set E)) := by
  rw [centralizerProjection, MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']

/-- The quotient of the actual centralizer by its central intersection
embeds into the ambient quotient. -/
def centralizerQuotientEmbedding (T : Subgroup E) [T.Normal] :
    (Subgroup.centralizer (T : Set E)) ⧸ T.subgroupOf (Subgroup.centralizer (T : Set E)) →* E ⧸ T :=
  QuotientGroup.lift _ (centralizerProjection T) (centralizerProjection_ker T).ge

theorem centralizerQuotientEmbedding_injective (T : Subgroup E) [T.Normal] :
    Function.Injective (centralizerQuotientEmbedding T) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (centralizerProjection_ker T).symm

@[simp] theorem centralizerQuotientEmbedding_mk
    (T : Subgroup E) [T.Normal] (c : Subgroup.centralizer (T : Set E)) :
    centralizerQuotientEmbedding T
      (QuotientGroup.mk' (T.subgroupOf (Subgroup.centralizer (T : Set E))) c) =
      QuotientGroup.mk' T (c : E) := rfl

/-- The centralizer is a p-group by the actual kernel and quotient, with
no centralizer-p-group assumption. The group-theoretic argument works even
without finiteness. -/
theorem centralizer_isPGroup (T : Subgroup E) [T.Normal] (p : ℕ)
    (hquotient : IsPGroup p (E ⧸ T)) (hcenter : IsPGroup p (Subgroup.center T)) :
    IsPGroup p (Subgroup.centralizer (T : Set E)) := by
  have hintersection : IsPGroup p (T ⊓ Subgroup.centralizer (T : Set E) : Subgroup E) := by
    rw [inf_centralizer_eq_map_center]
    exact hcenter.map T.subtype
  have hker : IsPGroup p (centralizerProjection T).ker := by
    rw [centralizerProjection_ker, ← Subgroup.inf_subgroupOf_right]
    exact hintersection.comap_subtype
  have htop := (hquotient.to_subgroup ⊤).comap_of_ker_isPGroup
    (centralizerProjection T) hker
  rw [Subgroup.comap_top] at htop
  exact htop.of_equiv (Subgroup.topEquiv (G := Subgroup.centralizer (T : Set E)))

/-- If `E = TD` and `D` centralizes `T`, the actual action image is exactly
the group of inner automorphisms, not merely an abstract isomorphic group. -/
theorem conjugationImage_eq_inner_of_centralizes_factor
    (T D : Subgroup E) [T.Normal] (hfactor : T ⊔ D = ⊤)
    (hcentral : D ≤ Subgroup.centralizer (T : Set E)) :
    conjugationImage T = (MulAut.conj : T →* MulAut T).range := by
  have hD : D.map (conjugationAction T) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, conjugationAction_ker]
    exact hcentral
  calc
    conjugationImage T = (⊤ : Subgroup E).map (conjugationAction T) :=
      MonoidHom.range_eq_map _
    _ = (T ⊔ D).map (conjugationAction T) := by rw [hfactor]
    _ = T.map (conjugationAction T) := by rw [Subgroup.map_sup, hD, sup_bot_eq]
    _ = (MulAut.conj : T →* MulAut T).range := by
      simpa only [T.range_subtype, conjugationAction_comp_subtype] using
        MonoidHom.map_range (conjugationAction T) T.subtype

/-- Nontriviality of the actual outer-action quotient rules out a
centralizing factor `D` in `E = TD`. -/
theorem not_le_centralizer_of_nontrivial_outer
    (T D : Subgroup E) [T.Normal] (hfactor : T ⊔ D = ⊤)
    [Nontrivial ((conjugationImage T) ⧸ innerActionSubgroup T)] :
    ¬ D ≤ Subgroup.centralizer (T : Set E) := by
  intro hcentral
  have hker : (outerActionMap T).ker = ⊤ := by
    rw [outerActionMap_ker]
    apply top_unique
    rw [← hfactor]
    exact sup_le_sup_left hcentral T
  obtain ⟨b, hb⟩ := exists_ne (1 : (conjugationImage T) ⧸ innerActionSubgroup T)
  obtain ⟨g, rfl⟩ := outerActionMap_surjective T b
  exact hb (MonoidHom.mem_ker.mp (by rw [hker]; trivial))

/-- The source proper-normalizer conclusion with noncentrality itself
derived from the nontrivial actual outer image and `E = TD`. -/
theorem normalizer_intersection_lt_of_nontrivial_outer
    (T D : Subgroup E) [T.Normal] [Group.IsPerfect T]
    (hfactor : T ⊔ D = ⊤)
    (hcentral : T ⊓ D ≤ (Subgroup.center T).map T.subtype)
    [Nontrivial ((conjugationImage T) ⧸ innerActionSubgroup T)] :
    T ⊓ Subgroup.normalizer D < T :=
  CentralDefectProperNormalizerR2.normalizer_intersection_lt T D hcentral
    (not_le_centralizer_of_nontrivial_outer T D hfactor)

end Feit.CentralDefectCentralizerGeometryR2
