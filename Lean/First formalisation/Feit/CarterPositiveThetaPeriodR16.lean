import Feit.CarterPositivePowerCompositionR16

/-! Powers of the original normalized theta are the actual theta at literal
representative powers. Weyl finite order then gives the unnormalized terminal
theta needed by the original source-matrix cancellation. -/
noncomputable section
namespace Feit.CarterPositiveThetaPeriodR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterOffGammaRawReverseR15
open CarterThetaCoefficientReturnR14 CarterRelativeActionR14
open RadicalAverageTranslationR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
  (phi : FieldAction C pin) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hG1 : FullToReducedGeometry C)
  (hG2 : AdditiveRootProduct C) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hchar : ∀ l : C.levi J,
    (phi.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C hgeo longest J rho)
    (positiveRelativeGamma C hgeo longest J rho))

include hBN hroot hgeo longest htwo hunramified hequal pin phi hproduct hcomm
  hG1 hG2 hJ hu hirr hcusp hchar hpositive

theorem theta_pow_value (r : ℕ)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    (rationalTheta (K := ℂ) (C.radical b J) (C.representative u)
      (z ^ C.coxeter.length u) ^ r) f.val =
      rationalTheta (K := ℂ) (C.radical b J) (C.representative u ^ r)
        (z ^ C.coxeter.length (u ^ r)) f.val := by
  induction r with
  | zero =>
    simpa only [pow_zero, C.coxeter.length_one, rationalTheta, Rat.cast_one,
      one_smul, Module.End.one_apply] using
      (CarterAdditiveWordValueR15.theta_one C (standardGeometry C hgeo) J hJ rho f).symm
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    have hm : QuotientGroup.mk' (D.B.subgroupOf D.N) (C.lift u ^ r) = u ^ r := by
      rw [map_pow, C.lift_quotient]
    have h := CarterPositivePowerCompositionR16.power_comp C hBN hroot hgeo longest
      htwo hunramified hequal pin phi hproduct hcomm hG1 hG2 J hJ u hu rho hirr hcusp
      hchar hpositive 1 r (C.lift u) (C.lift u ^ r)
      (by simpa only [pow_one] using C.lift_quotient u) hm f z hz
    simpa only [pow_one, pow_zero, mul_one, Nat.add_comm 1 r, Subgroup.coe_pow, pow_succ',
      RootCoordinates.representative] using h

theorem theta_period (r : ℕ) (horder : u ^ r = 1)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    (rationalTheta (K := ℂ) (C.radical b J) (C.representative u)
      (z ^ C.coxeter.length u) ^ r) f.val =
      theta (K := ℂ) (C.radical b J) (C.representative u ^ r) f.val := by
  have h := theta_pow_value C hBN hroot hgeo longest htwo hunramified hequal
    pin phi hproduct hcomm hG1 hG2 J hJ u hu rho hirr hcusp hchar hpositive r f z hz
  simpa only [horder, C.coxeter.length_one, pow_zero, rationalTheta,
    Rat.cast_one, one_smul] using h

end Feit.CarterPositiveThetaPeriodR16
