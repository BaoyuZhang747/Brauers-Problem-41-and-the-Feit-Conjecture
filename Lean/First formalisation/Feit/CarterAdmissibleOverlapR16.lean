import Feit.CarterOriginalSupportR16
import Feit.CarterOriginalAllBaseGeometryR15
import Feit.CarterOffGammaRawReverseR15

/-! Actual support overlap at an arbitrary admissible base. The radical is
a conjugate of an original-base p-group; the SAME original Levi has the
already proved trivial p-core. No overlap or local BN-pair is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleOverlapR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterMovingParabolicR15 CarterAllBaseLeviGeometryR15
open CarterMovingRootGroupsR15 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C)

include hBN hproduct hroot in
theorem radical_isPGroup (base : P.Base) (J : Finset I) :
    IsPGroup p (C.radical base J) := by
  obtain ⟨w, he⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  have hp := (CarterOriginalSupportConditionalR15.radical_isPGroup
    C hBN hproduct (C.imageSimple w⁻¹ J)).map (MulAut.conj (C.representative w)).toMonoidHom
  change IsPGroup p (C.conjugate (C.representative w)
    (C.radical b (C.imageSimple w⁻¹ J))) at hp
  rw [radical_conjugate C hBN hroot, image_inverse, he] at hp
  exact hp

variable (hgeo : LeviGeometry C) {k : Type*} [Field k] [Fintype k]
  (pin : SplitFieldPinning C k)

include hBN hproduct hroot hgeo pin in
theorem stable_overlap (base : P.Base) (J : Finset I)
    (hJ : J ⊆ b.support) (hJbase : J ⊆ base.support)
    (w : D.W) (hstable : C.imageSimple w J = J) :
    (C.radical base J).map (MulAut.conj (C.representative w)⁻¹).toMonoidHom ⊓
      C.parabolic base J ≤ C.radical base J := by
  letI : ((C.radical base J).subgroupOf (C.parabolic base J)).Normal :=
    (hgeo.full base J hJbase).normal
  have hn : C.representative w ∈ Subgroup.normalizer (C.levi J : Set G) := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change C.conjugate (C.representative w) (C.levi J) = _
    rw [levi_conjugate C hBN hroot, hstable]
  exact CarterSupportProjectionR15.inverse_conjugate_intersection_le_radical
    (C.parabolic base J) (C.levi J) (C.radical base J) le_sup_left le_sup_right
    (hgeo.full base J hJbase).disjoint (hgeo.full base J hJbase).product p
    (radical_isPGroup C hBN hproduct hroot base J) (C.representative w) hn
    (CarterLeviPCoreR16.normal_p_subgroup_eq_bot C hBN hproduct hroot pin
      (standardGeometry C hgeo) J hJ)

include hBN hproduct hroot hgeo pin in
theorem local_overlap (base : P.Base) (J K : Finset I)
    (hJ : J ⊆ b.support) (hJbase : J ⊆ base.support)
    (w : D.W) (hstable : C.imageSimple w J = J)
    (hn : C.representative w ∈ C.levi K) :
    ((localRadical C base J K).subgroupOf (C.levi K)).map
        (MulAut.conj (⟨C.representative w, hn⟩ : C.levi K)⁻¹).toMonoidHom ⊓
      (localParabolic C base J K).subgroupOf (C.levi K) ≤
        (localRadical C base J K).subgroupOf (C.levi K) := by
  intro x hx
  obtain ⟨u, hu, hux⟩ := hx.1
  have hm : (x : G) ∈ (C.radical base J).map
      (MulAut.conj (C.representative w)⁻¹).toMonoidHom := by
    refine ⟨(u : G), hu.1, ?_⟩
    exact congrArg (fun z : C.levi K => (z : G)) hux
  have hle : localParabolic C base J K ≤ C.parabolic base J :=
    sup_le le_sup_left (inf_le_left.trans le_sup_right)
  exact ⟨stable_overlap C hBN hproduct hroot hgeo pin base J hJ hJbase
    w hstable ⟨hm, hle hx.2⟩, x.property⟩

end Feit.CarterAdmissibleOverlapR16
