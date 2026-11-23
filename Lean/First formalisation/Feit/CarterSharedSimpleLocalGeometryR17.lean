import Feit.CarterSharedSimpleLongestR17
import Feit.CarterBaseRadicalReductionR16

/-! Local radicals at bases sharing the larger simple subsystem. The intersection
with its actual Levi is derived from root generation and the full Levi split. -/
noncomputable section
open scoped Classical Pointwise
namespace Feit.CarterSharedSimpleLocalGeometryR17
open CarterSplitRootCarrierR14 CarterBaseRadicalReductionR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def innerRootsU (base : P.Base) (J K : Finset I) : Subgroup G :=
  C.generatedRoots {a | base.IsPos a ∧ a ∈ C.rootsIn K ∧ a ∉ C.rootsIn J}

theorem innerRootsU_le_radical (base : P.Base) (J K : Finset I) :
    innerRootsU C base J K ≤ C.radical base J := by
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact le_iSup_of_le a (le_iSup_of_le ⟨ha.1, ha.2.2⟩ le_rfl)

theorem innerRootsU_le_levi (base : P.Base) (J K : Finset I) :
    innerRootsU C base J K ≤ C.levi K := by
  apply le_trans _ (show C.generatedRoots (C.rootsIn K) ≤ C.levi K from le_sup_right)
  refine iSup_le fun a => iSup_le fun ha => ?_
  exact le_iSup_of_le a (le_iSup_of_le ha.2.1 le_rfl)

theorem innerRootsU_sup_radical (base : P.Base) (J K : Finset I) (hJK : J ⊆ K) :
    innerRootsU C base J K ⊔ C.radical base K = C.radical base J := by
  apply le_antisymm
    (sup_le (innerRootsU_le_radical C base J K) (radical_antitone C base J K hJK))
  refine iSup_le fun a => iSup_le fun ha => ?_
  by_cases hk : a ∈ C.rootsIn K
  · have hh : C.rootGroup a ≤ innerRootsU C base J K :=
      le_iSup_of_le a (le_iSup_of_le
        (show a ∈ {i | base.IsPos i ∧ i ∈ C.rootsIn K ∧ i ∉ C.rootsIn J}
          from ⟨ha.1, hk, ha.2⟩) le_rfl)
    exact hh.trans le_sup_left
  · have hh : C.rootGroup a ≤ C.radical base K :=
      le_iSup_of_le a (le_iSup_of_le
        (show a ∈ {i | base.IsPos i ∧ i ∉ C.rootsIn K} from ⟨ha.1, hk⟩) le_rfl)
    exact hh.trans le_sup_right

theorem innerRootsU_eq_localRadical (hgeo : LeviGeometry C) (base : P.Base)
    (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ base.support) :
    innerRootsU C base J K = localRadical C base J K := by
  have hn : innerRootsU C base J K ≤ Subgroup.normalizer (C.radical base K) :=
    (innerRootsU_le_levi C base J K).trans
      (le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
        (show C.radical base K ≤ C.levi K ⊔ C.radical base K from le_sup_right)).mp
          (hgeo.full base K hK).normal))
  apply le_antisymm
    (le_inf (innerRootsU_le_radical C base J K) (innerRootsU_le_levi C base J K))
  intro x hx
  have hxprod : x ∈ (innerRootsU C base J K : Set G) * (C.radical base K : Set G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right
      (innerRootsU C base J K) (C.radical base K) hn,
      innerRootsU_sup_radical C base J K hJK]
    exact hx.1
  obtain ⟨l, hl, r, hr, he⟩ := hxprod
  change l * r = x at he
  have hrL : r ∈ C.levi K := by
    have hh := (C.levi K).mul_mem
      ((C.levi K).inv_mem (innerRootsU_le_levi C base J K hl)) hx.2
    rwa [← he, inv_mul_cancel_left] at hh
  have hr1 : r = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← (hgeo.full base K hK).disjoint]
    exact ⟨hrL, hr⟩
  rw [← he, hr1, mul_one]
  exact hl

theorem innerRootsU_eq_of_shared_support (base : P.Base) (J K : Finset I)
    (hK : K ⊆ b.support) (hbase : K ⊆ base.support) :
    innerRootsU C base J K = innerRootsU C b J K := by
  unfold innerRootsU
  congr 1
  ext a
  constructor
  · intro ha
    exact ⟨(CarterSharedSimpleLongestR17.isPos_iff_on_shared_span
      C base K hK hbase a ha.2.1).mp ha.1, ha.2⟩
  · intro ha
    exact ⟨(CarterSharedSimpleLongestR17.isPos_iff_on_shared_span
      C base K hK hbase a ha.2.1).mpr ha.1, ha.2⟩

theorem localRadical_eq_of_shared_support (hgeo : LeviGeometry C) (base : P.Base)
    (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support)
    (hbase : K ⊆ base.support) :
    localRadical C base J K = localRadical C b J K := by
  rw [← innerRootsU_eq_localRadical C hgeo base J K hJK hbase,
    ← innerRootsU_eq_localRadical C hgeo b J K hJK hK]
  exact innerRootsU_eq_of_shared_support C base J K hK hbase

theorem localParabolic_eq_of_shared_support (hgeo : LeviGeometry C) (base : P.Base)
    (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support)
    (hbase : K ⊆ base.support) :
    localParabolic C base J K = localParabolic C b J K := by
  unfold localParabolic
  rw [localRadical_eq_of_shared_support C hgeo base J K hJK hK hbase]

end Feit.CarterSharedSimpleLocalGeometryR17
