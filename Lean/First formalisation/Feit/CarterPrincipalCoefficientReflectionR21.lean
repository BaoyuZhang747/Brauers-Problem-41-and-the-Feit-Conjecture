import Feit.CarterPrincipalCoefficientGammaR21
import Feit.CarterActualWallWeylR17
import Feit.PositiveExtremeRayR17

/-! Coefficient conjugation keeps the same positive rays and the same original
Weyl representatives. The actual reflector uniqueness theorem identifies the
chosen elements; no compatibility of the choices is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalCoefficientReflectionR21
open CarterSplitRootCarrierR14 PrincipalLineCoefficientTransportR21
open CarterOriginalBaseFactProposalsR14
open CarterPrincipalCoefficientGammaR21 CarterGammaCanonicalReflectionR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)

theorem mapped_mem (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J (linearCharacterRepresentation lam)) :
    q ∈ relativeGamma C hgeo longest J
      (linearCharacterRepresentation (coefficientLine lam σ)) := by
  rw [relativeGamma_coefficient]
  exact hq

theorem mapped_extreme (q : X ⧸ C.rootSpan J)
    (hq : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J (linearCharacterRepresentation lam)) q) :
    PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J
        (linearCharacterRepresentation (coefficientLine lam σ))) q := by
  rw [positiveRelativeGamma_coefficient]
  exact hq

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hJ : J ⊆ b.support)

include hJ in
theorem chosenWeyl_coefficient (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J (linearCharacterRepresentation lam)) :
    chosenWeyl C hBN hroot hgeo longest J
        (linearCharacterRepresentation (coefficientLine lam σ)) q
        (mapped_mem C hgeo longest J lam σ q hq) =
      chosenWeyl C hBN hroot hgeo longest J (linearCharacterRepresentation lam) q hq := by
  apply CarterActualWallWeylR17.chosenWeyl_eq_actual
    C hBN hroot hgeo longest J hJ
    (linearCharacterRepresentation (coefficientLine lam σ)) q
    (mapped_mem C hgeo longest J lam σ q hq) _
    (chosen_pair C hBN hroot hgeo longest J (linearCharacterRepresentation lam) q hq).1
  · exact action_neg C hBN hroot hgeo longest J (linearCharacterRepresentation lam) q hq
  · exact action_line C hBN hroot hgeo longest J (linearCharacterRepresentation lam) q hq

include hJ in
theorem representative_coefficient (q : X ⧸ C.rootSpan J)
    (hq : q ∈ relativeGamma C hgeo longest J (linearCharacterRepresentation lam)) :
    C.representative (chosenWeyl C hBN hroot hgeo longest J
        (linearCharacterRepresentation (coefficientLine lam σ)) q
        (mapped_mem C hgeo longest J lam σ q hq)) =
      C.representative
        (chosenWeyl C hBN hroot hgeo longest J (linearCharacterRepresentation lam) q hq) := by
  exact congrArg C.representative
    (chosenWeyl_coefficient C hgeo longest J lam σ hBN hroot hJ q hq)

end Feit.CarterPrincipalCoefficientReflectionR21
