import Feit.CarterLeviPullbackR16
import Feit.CarterGammaMovingR15
import Feit.CarterOffGammaRawReverseR15
import Feit.CarterOriginalAllBaseGeometryR15

/-! The original fixed-base two-constituent fact applies to every actual
admissible base containing the original J. Base transitivity and the SAME
Levi representation pullback supply standard coordinates internally. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAdmissibleTwoConstituentsR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterMovingPairStabilizerR15 CarterMovingLeviEquivR15
open CarterTransportedBaseR15 CarterMovingParabolicR15 CarterAllBaseLeviGeometryR15
open CarterLeviPullbackR16 CarterOffGammaRawReverseR15 VirtualFiberProduct

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {d : ℕ}

theorem two_constituents_moving (w : D.W) (hgeo : LeviGeometry C)
    (base : P.Base) (J K : Finset I) (hw : C.imageSimple w J = K)
    (a : I) (hJa : insert a J ⊆ base.support)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (htwo : ∃ χ ψ : Irr (C.levi (insert a J)), χ ≠ ψ ∧
      rankOneCharacter C hgeo base J a hJa rho = fun x => χ x + ψ x) :
    ∃ χ ψ : Irr (C.levi (insert (C.act w a) K)), χ ≠ ψ ∧
      rankOneCharacter C hgeo (movedBase C w base) K (C.act w a)
        (rankOne_subset C w base J K hw a hJa)
        (movedRho C hBN hroot w J K hw rho) = fun x => χ x + ψ x := by
  obtain ⟨χ, ψ, hne, hsum⟩ := htwo
  let e := rankOneLeviEquiv C hBN hroot w J K hw a
  refine ⟨pullbackIrr e.symm χ, pullbackIrr e.symm ψ, ?_, ?_⟩
  · intro he
    apply hne
    apply Irr.ext
    intro x
    have h := congrArg (fun ζ : Irr (C.levi (insert (C.act w a) K)) => ζ (e x)) he
    simpa only [pullbackIrr_apply, MulEquiv.symm_apply_apply] using h
  · rw [rankOneCharacter_pullback C hBN hroot w hgeo base J K hw a hJa rho, hsum]
    funext x
    simp only [pullbackIrr_apply]
    rfl

variable (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)

include hBN hroot hproduct hcomm in
theorem exactly_two_admissible (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support)
    (a : I) (haJ : a ∉ J) (hJa : insert a J ⊆ base.support)
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho (wall C longest base J a)) :
    ∃ χ ψ : Irr (C.levi (insert a J)), χ ≠ ψ ∧
      rankOneCharacter C hgeo base J a hJa rho = fun x => χ x + ψ x := by
  obtain ⟨w, hbase⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  subst base
  let J0 := C.imageSimple w⁻¹ J
  let a0 := C.act w⁻¹ a
  have hforward : C.imageSimple w J0 = J := image_inverse C w J
  have ha0forward : C.act w a0 = a := by simp [a0, RootCoordinates.act]
  have hJa0 : insert a0 J0 ⊆ b.support := by
    have h := inverse_subset C (movedBase C w b) w rfl (insert a J) hJa
    simpa only [imageSimple_insert] using h
  have hJ0 : J0 ⊆ b.support := (Finset.subset_insert a0 J0).trans hJa0
  have ha0 : a0 ∈ b.support := hJa0 (Finset.mem_insert_self a0 J0)
  have ha0J : a0 ∉ J0 := by
    intro h
    have hm := (CarterMovingWallConditionsR15.act_mem_imageSimple_iff C w J0 a0).mpr h
    rw [hforward, ha0forward] at hm
    exact haJ hm
  let rho0 := pullRho C hBN hroot w J0 J hforward rho
  have hrho : movedRho C hBN hroot w J0 J hforward rho0 = rho :=
    movedRho_pullRho C hBN hroot w J0 J hforward rho
  have hirr0 : Representation.IsIrreducible rho0 :=
    (pullRho_isIrreducible_iff C hBN hroot w J0 J hforward rho).mpr hirr
  have hcusp0 : Cuspidal C J0 rho0 :=
    pullRho_cuspidal C hBN hroot hproduct hcomm (standardGeometry C hgeo)
      w J0 J hJ0 hJ hforward rho hcusp
  have hpair0 : pairStabilizes C J0 rho0 (wall C longest b J0 a0) := by
    apply (pairStabilizes_moving_iff C hBN hroot w (wall C longest b J0 a0)
      J0 J hforward rho0).mp
    rw [hrho]
    have he := CarterAllBaseLongestConjugationR15.wall_conjugate
      C longest b w J0 a0 hJa0
    rw [hforward, ha0forward] at he
    rw [← he]
    exact hpair
  have htwo0 := htwo J0 a0 ha0 ha0J hJa0 d rho0 hirr0 hcusp0 hpair0
  have hm := two_constituents_moving C hBN hroot w hgeo b J0 J hforward
    a0 hJa0 rho0 htwo0
  have hpacked : ∃ (hx : insert (C.act w a0) J ⊆ (movedBase C w b).support),
      ∃ χ ψ : Irr (C.levi (insert (C.act w a0) J)), χ ≠ ψ ∧
        rankOneCharacter C hgeo (movedBase C w b) J (C.act w a0) hx rho =
          fun x => χ x + ψ x := by
    refine ⟨rankOne_subset C w b J0 J hforward a0 hJa0, ?_⟩
    simpa only [hrho] using hm
  rw [ha0forward] at hpacked
  obtain ⟨_, hresult⟩ := hpacked
  exact hresult

end Feit.CarterAdmissibleTwoConstituentsR16
