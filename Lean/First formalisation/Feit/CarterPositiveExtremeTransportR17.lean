import Feit.PositiveExtremeEquivR17
import Feit.CarterPairGammaActionR16

/-! Actual positive pair transport permutes genuine relative extreme rays.
Only forward ambient positivity is required: finiteness gives surjectivity.
No chosen simple system or projection-injectivity premise is supplied. -/
noncomputable section
namespace Feit.CarterPositiveExtremeTransportR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (w : D.W) (hw : pairStabilizes C J rho w)
  (hpositive : ∀ a ∈ Gamma C hgeo longest J rho, b.IsPos a → b.IsPos (C.act w a))

include hBN hroot hpositive in
theorem image_positiveRelativeGamma :
    relativeEquiv C J w hw.1 '' positiveRelativeGamma C hgeo longest J rho =
      positiveRelativeGamma C hgeo longest J rho := by
  apply PositiveExtremeEquivR17.image_eq_of_mapsTo
  · exact (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image
      (relativeRoot C J)
  · rintro q ⟨a, ha, rfl⟩
    refine ⟨C.act w a, ⟨?_, hpositive a ha.1 ha.2⟩, ?_⟩
    · exact (CarterPairGammaActionR16.act_mem_iff
        C hBN hroot hgeo longest J rho w hw a).mpr ha.1
    · exact (relativeEquiv_root C J w hw.1 a).symm

include hBN hroot hpositive in
theorem extreme_iff (q : X ⧸ C.rootSpan J) :
    ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho)
      (relativeEquiv C J w hw.1 q) ↔
        ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q :=
  PositiveExtremeEquivR17.extreme_iff (relativeEquiv C J w hw.1)
    (image_positiveRelativeGamma C hBN hroot hgeo longest J rho w hw hpositive) q

end Feit.CarterPositiveExtremeTransportR17
