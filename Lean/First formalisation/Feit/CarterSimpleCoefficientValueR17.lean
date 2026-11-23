import Feit.CarterExtremeSimpleStepR17
import Feit.CarterRootAdmissibleCompositionR16
import Feit.CoefficientThetaCompositionR17

/-! Actual coefficient averages compose along a positive relative simple step.
The three original index factors are retained literally. The sign condition is
proved from the extreme ray, without an ambient length-additivity premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleCoefficientValueR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterCoefficientIntertwinerR15 CoefficientThetaCompositionR17
open CarterThetaCoefficientReturnR14 RadicalAverageTranslationR14
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem coefficientTheta_comp_simple {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (v : D.W) (hv : pairStabilizes C J rho v)
    (hpos : (relativeEquiv C J v hv.1).symm q ∈
      positiveRelativeGamma C hgeo longest J rho)
    (n m : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n =
      chosenWeyl C hBN hroot hgeo longest J rho q hq)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    (T S : Module.End ℂ (Fin d → ℂ))
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    ((z ^ C.coxeter.length (chosenWeyl C hBN hroot hgeo longest J rho q hq) : ℚ) : ℂ) •
      coefficientTheta (C.radical b J) (n : G) T
        (((z ^ C.coxeter.length v : ℚ) : ℂ) •
          coefficientTheta (C.radical b J) (m : G) S f.val) =
      ((z ^ C.coxeter.length
        (chosenWeyl C hBN hroot hgeo longest J rho q hq * v) : ℚ) : ℂ) •
        coefficientTheta (C.radical b J) ((n : G) * (m : G)) (T * S) f.val := by
  have hraw := CarterRootAdmissibleCompositionR16.theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2 J J J hJ hJ hJ
    (chosenWeyl C hBN hroot hgeo longest J rho q hq) v
    (chosen_pair C hBN hroot hgeo longest J rho q hq).1 hv.1
    n m hn hm rho hirr hcusp f z hz
    (CarterExtremeSimpleStepR17.lifted_simple_step_admissible C hBN hroot hgeo
      longest J hJ rho q hq hext v hv hpos m hm)
  simp only [rationalTheta, LinearMap.smul_apply, map_smul] at hraw
  rw [map_smul, coefficientTheta_comp_apply]
  simpa only [coefficientTheta, LinearMap.comp_apply, map_smul, smul_smul, mul_comm]
    using congrArg ((T * S).compLeft G) hraw

end Feit.CarterSimpleCoefficientValueR17
