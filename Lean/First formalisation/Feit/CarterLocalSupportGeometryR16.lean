import Feit.CarterOriginalSupportR16
import Feit.CarterStableWallOutsideParabolicR16

/-! The original overlap and off-identity support properties restrict to
the actual local parabolic inside the larger Levi. No local BN-pair or
independent overlap/nonmembership condition is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLocalSupportGeometryR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem local_parabolic_le_full (J K : Finset I) :
    localParabolic C b J K ≤ C.parabolic b J :=
  sup_le le_sup_left (inf_le_left.trans le_sup_right)

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct hroot hgeo pin in
theorem local_overlap (J K : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hstable : C.imageSimple w J = J)
    (hn : C.representative w ∈ C.levi K) :
    ((localRadical C b J K).subgroupOf (C.levi K)).map
        (MulAut.conj (⟨C.representative w, hn⟩ : C.levi K)⁻¹).toMonoidHom ⊓
      (localParabolic C b J K).subgroupOf (C.levi K) ≤
        (localRadical C b J K).subgroupOf (C.levi K) := by
  intro x hx
  obtain ⟨u, hu, hux⟩ := hx.1
  have huR : (u : G) ∈ C.radical b J := hu.1
  have hm : (x : G) ∈ (C.radical b J).map
      (MulAut.conj (C.representative w)⁻¹).toMonoidHom := by
    refine ⟨(u : G), huR, ?_⟩
    exact congrArg (fun z : C.levi K => (z : G)) hux
  have hxR := CarterOriginalSupportR16.stable_overlap C hBN hproduct hroot hgeo pin
    J hJ w hstable ⟨hm, local_parabolic_le_full C J K hx.2⟩
  exact ⟨hxR, x.property⟩

include hBN hproduct hroot hgeo pin in
theorem local_representative_not_mem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J)
    (hstable : C.imageSimple (standardWall C longest J a) J = J)
    (hn : C.representative (standardWall C longest J a) ∈ C.levi (insert a J)) :
    (⟨C.representative (standardWall C longest J a), hn⟩ : C.levi (insert a J)) ∉
      (localParabolic C b J (insert a J)).subgroupOf (C.levi (insert a J)) := by
  intro hmem
  exact CarterStableWallOutsideParabolicR16.representative_not_mem
    C hBN hproduct hroot hgeo pin longest J hJ a ha haJ hstable
    (local_parabolic_le_full C J (insert a J) hmem)

end Feit.CarterLocalSupportGeometryR16
