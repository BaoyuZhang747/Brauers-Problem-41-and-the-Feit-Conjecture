import Feit.CarterAveragedCoefficientTransportR16
import Feit.CarterOriginalCorrectedValueR16
import Feit.CarterCoefficientIntertwinerR15

/-! The literal original corrected D acting on a normalized coefficient
endomorphism. Landing is the existing coefficientThetaMap construction on
the SAME original coinduced carrier. The target is the actual conjugate
representative and sourceUnit-conjugated coefficient; no target support or
Hecke-basis identification is assumed. -/
noncomputable section
namespace Feit.CarterCorrectedCoefficientValueR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterThetaCoefficientReturnR14
open CarterArbitraryMovingThetaR15 CarterRelativeActionR14
open CarterCoefficientIntertwinerR15 CarterOriginalCorrectedPeriodR16
open RadicalAverageTranslationR14
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem corrected_coefficient_value {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (phi : FieldAction C pin)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) (u v : D.W)
    (hu : C.imageSimple u J = J) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (Xi : Representation ℂ
      (CyclicLiftQuotientR14.carrier phi.phi (C.levi J) (C.representative u))
      (Fin d → ℂ))
    (hext : ∀ l : C.levi J,
      Xi (lowerHom phi.phi (C.levi J) (C.representative u) l) = rho l)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (T : Module.End ℂ (Fin d → ℂ))
    (hT : ∀ (l : C.levi J) (x : Fin d → ℂ),
      T (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) l) x) =
        rho l (T x))
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) T hT
    let A := sourceUnit phi.phi (C.levi J) (C.representative u) Xi
    (corrected C hBN hroot hgeo phi J hJ u hu rho Xi hext z
      (((z ^ C.coxeter.length v : ℚ) : ℂ) • E f)).val =
      (A.val * T * A.inv).compLeft G
        (rationalTheta (K := ℂ) (C.radical b J)
          (C.representative u * C.representative v * (C.representative u)⁻¹)
          (z ^ C.coxeter.length (u * v * u⁻¹))
          (corrected C hBN hroot hgeo phi J hJ u hu rho Xi hext z f).val) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
    rho (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) T hT
  have hE : (((z ^ C.coxeter.length v : ℚ) : ℂ) • E f).val =
      T.compLeft G (rationalTheta (K := ℂ) (C.radical b J) (C.representative v)
        (z ^ C.coxeter.length v) f.val) := by
    funext x
    change ((z ^ C.coxeter.length v : ℚ) : ℂ) •
        T (theta (K := ℂ) (C.radical b J) (C.representative v) f.val x) =
      T (((z ^ C.coxeter.length v : ℚ) : ℂ) •
        theta (K := ℂ) (C.radical b J) (C.representative v) f.val x)
    exact (T.map_smul _ _).symm
  have hd := CarterOriginalCorrectedValueR16.corrected_value
    C hBN hroot hgeo phi J hJ u hu rho Xi hext z
    (((z ^ C.coxeter.length v : ℚ) : ℂ) • E f)
  rw [hE] at hd
  have hv := CarterAveragedCoefficientTransportR16.averaged_coefficient_value
    C hBN hroot hgeo longest htwo hunramified hequal pin phi hproduct hcomm hG1 hG2
    J hJ u v hu rho hirr hcusp hpair Xi hext hpositive T f z hz
  have hf := CarterOriginalCorrectedValueR16.corrected_value
    C hBN hroot hgeo phi J hJ u hu rho Xi hext z f
  dsimp only at hv
  rw [← hf] at hv
  exact hd.trans hv

end Feit.CarterCorrectedCoefficientValueR16
