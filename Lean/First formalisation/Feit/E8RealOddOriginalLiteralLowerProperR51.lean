import Feit.E8RealOddOriginalNormalizerProperR50

/-! Bind the proper-normalizer deduction to the SAME lower subgroup C used
by induction. Its ambient image, normality and cardinality are transported
through the literal inclusion M -> G. No properness input is added. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalLiteralLowerProperR51

theorem original_literal_lower_proper
    {G Splus : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Group Splus] [Finite Splus]
    (M : Subgroup G) (C : Subgroup M) [C.Normal]
    (s : Splus) (hs : s ≠ 1) (hcentre : Subgroup.center Splus = ⊥)
    (hdual : Nat.card C = Nat.card (Subgroup.centralizer ({s} : Set Splus)))
    (hLang : Nat.card G = Nat.card Splus) : M < ⊤ := by
  have hCM : C.map M.subtype ≤ M := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hC : (C.map M.subtype).subgroupOf M = C := by
    change (C.map M.subtype).comap M.subtype = C
    exact Subgroup.comap_map_eq_self_of_injective M.subtype_injective C
  letI : ((C.map M.subtype).subgroupOf M).Normal := by
    rw [hC]
    infer_instance
  apply E8RealOddOriginalNormalizerProperR50.original_normalizer_proper
    s hs hcentre (C.map M.subtype) M hCM
  · rw [Subgroup.card_map_of_injective M.subtype_injective]
    exact hdual
  · exact hLang

set_option pp.maxSteps 20000 in
#check original_literal_lower_proper
end Feit.E8RealOddOriginalLiteralLowerProperR51
