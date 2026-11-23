import Feit.CarterGlobalPCoreR16
import Feit.CarterPositiveLeviIntersectionR15

/-! The original positive Levi subgroup is Sylow in the same Levi. Normal
p-subgroups of that Levi lie in it; their local core still has to be killed. -/
noncomputable section
namespace Feit.CarterLeviSylowR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterPositiveLeviIntersectionR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hBN : SplitBNAxioms C p)
  (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support)

include hproduct hBN in
theorem positiveLeviU_isPGroup : IsPGroup p (positiveLeviU C J) := by
  apply hBN.U_pgroup.to_le
  rw [← positiveLeviU_sup_radical C hBN hproduct J]
  exact le_sup_left

include pin hproduct hBN hgeo hJ in
theorem positiveLeviU_maximal_p (H : Subgroup G) (hpH : IsPGroup p H)
    (hHL : H ≤ C.levi J) (hVH : positiveLeviU C J ≤ H) :
    H = positiveLeviU C J := by
  have hs := hgeo.full J hJ
  have hRN : C.levi J ≤ Subgroup.normalizer (C.radical b J) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show C.radical b J ≤ C.levi J ⊔ C.radical b J from le_sup_right)).mp hs.normal)
  have hpR : IsPGroup p (C.radical b J) := by
    apply hBN.U_pgroup.to_le
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    exact le_sup_right
  have hpHR : IsPGroup p (H ⊔ C.radical b J : Subgroup G) :=
    hpH.to_sup_of_normal_right' hpR (hHL.trans hRN)
  have hUHR : D.U ≤ H ⊔ C.radical b J := by
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    exact sup_le_sup_right hVH _
  have he : H ⊔ C.radical b J = D.U :=
    CarterGlobalPCoreR16.U_maximal_p C pin hproduct hBN _ hpHR hUHR
  apply le_antisymm _ hVH
  intro x hx
  rw [positiveLeviU_eq_U_inf_levi C hBN hproduct hgeo J hJ]
  exact ⟨by rw [← he]; exact (show H ≤ H ⊔ C.radical b J from le_sup_left) hx, hHL hx⟩

include pin hproduct hBN hgeo hJ in
theorem levi_maximal_p (H : Subgroup (C.levi J)) (hpH : IsPGroup p H)
    (hVH : (positiveLeviU C J).subgroupOf (C.levi J) ≤ H) :
    H = (positiveLeviU C J).subgroupOf (C.levi J) := by
  have he : H.map (C.levi J).subtype = positiveLeviU C J := by
    apply positiveLeviU_maximal_p C pin hproduct hBN hgeo J hJ _
      (hpH.map (C.levi J).subtype)
    · rintro x ⟨y, hy, rfl⟩
      exact y.property
    · intro x hx
      let y : C.levi J := ⟨x, positiveLeviU_le_levi C J hx⟩
      exact ⟨y, hVH hx, rfl⟩
  apply le_antisymm _ hVH
  intro x hx
  change (x : G) ∈ positiveLeviU C J
  rw [← he]
  exact ⟨x, hx, rfl⟩

def leviSylow : Sylow p (C.levi J) :=
  { toSubgroup := (positiveLeviU C J).subgroupOf (C.levi J)
    isPGroup' := (positiveLeviU_isPGroup C hproduct hBN J).comap_subtype
    is_maximal' := fun hpH hVH => levi_maximal_p C pin hproduct hBN hgeo J hJ _ hpH hVH }

include pin hproduct hBN hgeo hJ in
theorem normal_p_subgroup_le_positive (H : Subgroup (C.levi J))
    (hH : H.Normal) (hpH : IsPGroup p H) :
    H ≤ (positiveLeviU C J).subgroupOf (C.levi J) := by
  letI : H.Normal := hH
  have hpV : IsPGroup p ((positiveLeviU C J).subgroupOf (C.levi J)) :=
    (positiveLeviU_isPGroup C hproduct hBN J).comap_subtype
  have he := levi_maximal_p C pin hproduct hBN hgeo J hJ _
    (hpV.to_sup_of_normal_right hpH) le_sup_left
  exact (show H ≤ (positiveLeviU C J).subgroupOf (C.levi J) ⊔ H from le_sup_right).trans he.le

end Feit.CarterLeviSylowR16
