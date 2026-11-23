import Feit.CarterFaithfulRelativeActionR17
import Feit.CarterGammaReflectionCovarianceR17

/-! Canonical relative reflections determine the same original Weyl element.
Whole-quotient faithfulness lifts span uniqueness and conjugation to the
original pair stabilizer. No faithfulness on the Gamma span is assumed. -/
noncomputable section
namespace Feit.CarterGammaWeylCovarianceR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem chosenWeyl_eq_of_span_eq (q r : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hr : r ∈ relativeGamma C hgeo longest J rho)
    (hspan : Submodule.span ℚ {q} = Submodule.span ℚ {r}) :
    chosenWeyl C hBN hroot hgeo longest J rho q hq =
      chosenWeyl C hBN hroot hgeo longest J rho r hr := by
  apply CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C J hJ _ _
    (chosen_pair C hBN hroot hgeo longest J rho q hq).1
    (chosen_pair C hBN hroot hgeo longest J rho r hr).1
  exact action_eq_of_span_eq C hBN hroot hgeo longest J rho q hq r hr hspan

include hJ in
theorem chosenWeyl_conjugate (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J rho)
    (w : D.W) (hw : pairStabilizes C J rho w) :
    chosenWeyl C hBN hroot hgeo longest J rho (relativeEquiv C J w hw.1 q)
      (CarterPairGammaActionR16.relativeGamma_mapsTo
        C hBN hroot hgeo longest J rho w hw hq) =
      w * chosenWeyl C hBN hroot hgeo longest J rho q hq * w⁻¹ := by
  apply CarterFaithfulRelativeActionR17.eq_of_relativeEquiv_eq C J hJ _ _
    (chosen_pair C hBN hroot hgeo longest J rho _ _).1
    (CarterGammaReflectionCovarianceR17.stable_conjugate C J w _ hw.1
      (chosen_pair C hBN hroot hgeo longest J rho q hq).1)
  exact (CarterGammaReflectionCovarianceR17.action_conjugate
    C hBN hroot hgeo longest J rho q hq w hw).trans
    (CarterGammaReflectionCovarianceR17.relativeEquiv_conjugate C J w _ hw.1
      (chosen_pair C hBN hroot hgeo longest J rho q hq).1).symm

end Feit.CarterGammaWeylCovarianceR17
