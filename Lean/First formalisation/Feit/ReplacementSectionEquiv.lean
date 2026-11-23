import Feit.ReplacementQuotients
import Mathlib.GroupTheory.IsPerfect

/-! The actual replacement chief section is isomorphic to the original
chief section, by restricting the published ambient quotient isomorphism. -/

noncomputable section
namespace Feit.ReplacementQuotients

variable {G A : Type*} [Group G] [Group A]

def subgroupImageQuotientEquiv (H N : Subgroup G) [N.Normal] :
    H ⧸ N.subgroupOf H ≃* H.map (QuotientGroup.mk' N) :=
  (QuotientGroup.quotientMulEquivOfEq (show N.subgroupOf H =
      ((QuotientGroup.mk' N).subgroupMap H).ker by
    rw [Subgroup.ker_subgroupMap, QuotientGroup.ker_mk'])).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' N).subgroupMap H)
      ((QuotientGroup.mk' N).subgroupMap_surjective H))

variable (Z₀ : Subgroup G) [Z₀.Normal] (Z : Subgroup A) [Z.Normal]
  (e : A ⧸ Z ≃* G ⧸ Z₀) (L₀ : Subgroup G) [L₀.Normal]

/-- Restrict the actual quotient isomorphism to the corresponding upper subgroup. -/
def sectionMap : correspondingSubgroup Z₀ Z e L₀ →* L₀.map (QuotientGroup.mk' Z₀) where
  toFun l := ⟨e (QuotientGroup.mk' Z l), l.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' l m := Subtype.ext (by simp)

omit [L₀.Normal] in
theorem sectionMap_surjective : Function.Surjective (sectionMap Z₀ Z e L₀) := by
  intro x
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective Z (e.symm x)
  have hal : a ∈ correspondingSubgroup Z₀ Z e L₀ := by
    change e (QuotientGroup.mk' Z a) ∈ L₀.map (QuotientGroup.mk' Z₀)
    rw [ha, e.apply_symm_apply]
    exact x.property
  refine ⟨⟨a, hal⟩, ?_⟩
  apply Subtype.ext
  change e (QuotientGroup.mk' Z a) = x
  rw [ha, e.apply_symm_apply]

theorem sectionMap_kernel :
    (sectionMap Z₀ Z e L₀).ker = Z.subgroupOf (correspondingSubgroup Z₀ Z e L₀) := by
  ext l
  constructor
  · intro h
    have he : e (QuotientGroup.mk' Z l) = 1 := congrArg Subtype.val h
    have hq : QuotientGroup.mk' Z l = 1 := e.injective (he.trans (map_one e).symm)
    exact (QuotientGroup.eq_one_iff (N := Z) (l : A)).mp hq
  · intro h
    apply Subtype.ext
    change e (QuotientGroup.mk' Z l) = 1
    have hz : QuotientGroup.mk' Z (l : A) = 1 :=
      (QuotientGroup.eq_one_iff (N := Z) (l : A)).mpr h
    exact (congrArg e hz).trans (map_one e)

/-- The chief-section isomorphism is derived from the actual quotient
correspondence, not included as a replacement assumption. -/
def correspondingSectionEquiv :
    (correspondingSubgroup Z₀ Z e L₀) ⧸ Z.subgroupOf (correspondingSubgroup Z₀ Z e L₀) ≃*
      L₀ ⧸ Z₀.subgroupOf L₀ :=
  ((QuotientGroup.quotientMulEquivOfEq (sectionMap_kernel Z₀ Z e L₀).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (sectionMap Z₀ Z e L₀)
      (sectionMap_surjective Z₀ Z e L₀))).trans
    (subgroupImageQuotientEquiv L₀ Z₀).symm

theorem correspondingSection_perfect [Group.IsPerfect (L₀ ⧸ Z₀.subgroupOf L₀)] :
    Group.IsPerfect ((correspondingSubgroup Z₀ Z e L₀) ⧸
      Z.subgroupOf (correspondingSubgroup Z₀ Z e L₀)) :=
  Group.IsPerfect.ofSurjective (f := (correspondingSectionEquiv Z₀ Z e L₀).symm.toMonoidHom)
    (correspondingSectionEquiv Z₀ Z e L₀).symm.surjective

end Feit.ReplacementQuotients
