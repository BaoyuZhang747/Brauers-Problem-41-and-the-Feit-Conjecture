import Feit.CarterExtremeOriginalQuadraticR17
import Feit.CarterActualWallWeylR17

/-! The actual chosen Weyl reflection of a positive extreme Gamma vector has
a positive quadratic on the original induced carrier. Its admissible wall
witness is extracted from Gamma and identified with the SAME Weyl element. -/
noncomputable section
open scoped Classical
namespace Feit.CarterCanonicalExtremeQuadraticR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_positive_normalization {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J rho) q)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
    let hp := chosen_pair C hBN hroot hgeo longest J rho q hq
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    ∀ S : (Module.End ℂ (Fin d → ℂ))ˣ,
    ∀ hS : ∀ (l : C.levi J) (x : Fin d → ℂ),
      S.val (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hp.1)
          l) x) = rho l (S.val x),
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hp.1)
      S.val hS
    ∃ t : ℂ × ℚ, PositiveNormalization E.toLinearMap t := by
  obtain ⟨a, ha, hqa⟩ := hq
  subst q
  let v := chosenWeyl C hBN hroot hgeo longest J rho (relativeRoot C J a) ⟨a, ha, rfl⟩
  have hp := chosen_pair C hBN hroot hgeo longest J rho (relativeRoot C J a) ⟨a, ha, rfl⟩
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  dsimp only
  intro S hS
  obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
  have hw : v = wall C longest base J a :=
    CarterActualWallWeylR17.chosenWeyl_eq_wall
      C hBN hroot hgeo longest J hJ rho base a
      ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
  have hv2 : v ^ 2 = 1 := by simpa only [hw] using hsquare
  exact CarterExtremeOriginalQuadraticR17.exists_positive_normalization
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ base a haJ hbase v hw hv2 rho hirr hcusp hp hunequal hext S hS z hz

end Feit.CarterCanonicalExtremeQuadraticR17
