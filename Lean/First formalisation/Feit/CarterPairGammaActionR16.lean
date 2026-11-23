import Feit.CarterPairPositiveSignsR16

/-! The actual pair stabilizer permutes Gamma and its literal quotient images.
No Gamma-action or reflection-system premise is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPairGammaActionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (w : D.W) (hpair : pairStabilizes C J rho w)

include hBN hroot

include hpair in
theorem act_mem_iff (a : I) :
    C.act w a ∈ Gamma C hgeo longest J rho ↔ a ∈ Gamma C hgeo longest J rho := by
  have h := CarterFieldGammaPowersR15.Gamma_moving_to_iff C hBN hroot hgeo longest
    w J J hpair.1 rho a
  have he := CarterGammaCharacterR15.Gamma_eq C hgeo longest J
    (movedRho C hBN hroot w J J hpair.1 rho) rho
    (CarterPairPositiveSignsR16.moved_character_eq_of_pair C hBN hroot J rho w hpair)
  rw [he] at h
  exact h

include hpair in
theorem image_Gamma :
    (C.act w) '' Gamma C hgeo longest J rho = Gamma C hgeo longest J rho := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (act_mem_iff C hBN hroot hgeo longest J rho w hpair z).mpr hz
  · intro ha
    have he : C.act w (C.act w⁻¹ a) = a := by simp [RootCoordinates.act]
    refine ⟨C.act w⁻¹ a, ?_, he⟩
    apply (act_mem_iff C hBN hroot hgeo longest J rho w hpair _).mp
    rwa [he]

theorem relativeGamma_mapsTo :
    Set.MapsTo (relativeEquiv C J w hpair.1)
      (relativeGamma C hgeo longest J rho) (relativeGamma C hgeo longest J rho) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨C.act w a, (act_mem_iff C hBN hroot hgeo longest J rho w hpair a).mpr ha,
    (relativeEquiv_root C J w hpair.1 a).symm⟩

theorem image_relativeGamma :
    (relativeEquiv C J w hpair.1) '' relativeGamma C hgeo longest J rho =
      relativeGamma C hgeo longest J rho := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact relativeGamma_mapsTo C hBN hroot hgeo longest J rho w hpair hx
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, hza⟩ := (Set.ext_iff.mp
      (image_Gamma C hBN hroot hgeo longest J rho w hpair) a).mpr ha
    refine ⟨relativeRoot C J z, ⟨z, hz, rfl⟩, ?_⟩
    rw [relativeEquiv_root, hza]

end Feit.CarterPairGammaActionR16
