import Feit.CarterRootAdmissibleCompositionR16
import Feit.CarterPairPositiveSignsR16

/-! The extra theta average in the original D transports the actual theta
operator of a pair stabilizer. Both sides are evaluated at the same literal
product n*m. The Gamma and sign conditions are derived from the original pair
and positive-system hypotheses, not supplied as a composition law. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPairThetaTransportR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterMovingRankOneR15
open CarterThetaCoefficientReturnR14 CarterRelativeActionR14
open CarterPairPositiveSignsR16 CarterOffGammaRawReverseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem theta_transport {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hchar : ∀ l : C.levi J,
      (phi.fieldRho J (movedRho C hBN hroot u J J hu rho)).character l = rho.character l)
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (n m : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = u)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    (f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    rationalTheta (K := ℂ) (C.radical b J) (n : G) (z ^ C.coxeter.length u)
        (rationalTheta (K := ℂ) (C.radical b J) (m : G)
          (z ^ C.coxeter.length v) f.val) =
      rationalTheta (K := ℂ) (C.radical b J)
        ((n : G) * (m : G) * (n : G)⁻¹) (z ^ C.coxeter.length (u * v * u⁻¹))
        (rationalTheta (K := ℂ) (C.radical b J) (n : G)
          (z ^ C.coxeter.length u) f.val) := by
  have hleft := CarterRootAdmissibleCompositionR16.theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J J J hJ hJ hJ u v hu hpair.1 n m hn hm rho hirr hcusp f z hz (by
      intro a ha hp hnpos
      rw [Gamma_lift_eq_of_pair C hBN hroot hgeo longest J rho v hpair m hm] at ha
      exact (hnpos (CarterRelativePositiveSignsR15.ambient_positive C hgeo longest
        J hJ rho rho u hu hpositive a ha hp)).elim)
  have hconj : C.imageSimple (u * v * u⁻¹) J = J :=
    (CarterMovingPairStabilizerR15.imageSimple_conjugate_iff C u v J J hu).mpr hpair.1
  have hlift : QuotientGroup.mk' (D.B.subgroupOf D.N) (n * m * n⁻¹) =
      u * v * u⁻¹ := by
    rw [map_mul, map_mul, map_inv, hn, hm]
  have hGamma : Gamma C hgeo longest J (transportedRho C J J (n : G)
      (inverse_levi_mem C hBN hroot J J u hu n hn) rho) =
      Gamma C hgeo longest J rho := by
    simpa only [pow_one] using CarterMovingPowerGammaR15.Gamma_lift_pow_eq
      C hBN hroot hgeo longest phi J u hu rho hchar 1 n (by simpa only [pow_one] using hn)
  have hright := CarterRootAdmissibleCompositionR16.theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J J J hJ hJ hJ (u * v * u⁻¹) u hconj hu (n * m * n⁻¹) n hlift hn
    rho hirr hcusp f z hz (by
      intro a ha hp _
      rw [hGamma] at ha
      exact inverse_ambient_positive C hBN hroot hgeo longest phi J hJ u hu rho
        hchar hpositive a ha hp)
  calc
    _ = rationalTheta (K := ℂ) (C.radical b J) ((n : G) * (m : G))
        (z ^ C.coxeter.length (u * v)) f.val := hleft
    _ = _ := by
      symm
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel,
        mul_one] using hright

end Feit.CarterPairThetaTransportR16
