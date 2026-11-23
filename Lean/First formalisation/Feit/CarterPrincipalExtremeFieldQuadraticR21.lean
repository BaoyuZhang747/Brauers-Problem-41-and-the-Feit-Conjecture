import Feit.CarterPrincipalExtremeCoordinatesR19
import Feit.CarterAssociatedPrincipalFieldQuadraticR21

/-! An actual principal extreme ray chooses its adapted standard target.
The original simple-group field action derives parameter card(k) for the
SAME original coefficient operator, uniformly in its coefficient unit.
No finite rank-one map, wall, sign or parameter identification is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalExtremeFieldQuadraticR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

include hSimple in
theorem exists_target_normalization {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (F : FieldAction C pin) (hpfield : orderOf (p : ZMod 5) = 4)
    (hfour : 4 ∣ orderOf F.phi)
    (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
    (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam)) q) :
    let v := chosenWeyl C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq
    let hp := chosen_pair C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq
    ∃ w : D.W, ∃ i : b.support,
      w * v * w⁻¹ = standardWall C (standardLongest C longest) ∅ i.val ∧
      letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
        (hgeo.full b ∅ (Finset.empty_subset _)).normal
      ∀ S0 : (Module.End ℂ (Fin 1 → ℂ))ˣ,
      ∀ hS0 : ∀ (l : C.levi ∅) (x : Fin 1 → ℂ),
        S0.val (linearCharacterRepresentation lam
          (inverseLeviAction (C.levi ∅) (C.representative v)
            (CarterSourceFieldCharacterR15.representative_normalizes
              C hBN hroot ∅ v hp.1) l) x) =
          linearCharacterRepresentation lam l (S0.val x),
      let E := coefficientThetaMap (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
        le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
        (hgeo.full b ∅ (Finset.empty_subset _)).product
        (linearCharacterRepresentation lam) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot ∅ v hp.1)
        S0.val hS0
      ∀ z : ℚ, z ^ 2 = (Fintype.card k : ℚ) →
      ∃ a : ℂ, PositiveNormalization E.toLinearMap (a, (Fintype.card k : ℚ)) := by
  obtain ⟨w, i, hwall, hsign⟩ :=
    CarterPrincipalExtremeCoordinatesR19.exists_target
      C hBN hroot hgeo longest (linearCharacterRepresentation lam) q hq hext
  dsimp only
  refine ⟨w, i, hwall, ?_⟩
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  intro S0 hS0
  intro z hz
  exact CarterAssociatedPrincipalFieldQuadraticR21.exists_prescribed_normalization
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    F hpfield hfour lam horder w
    (chosenWeyl C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq)
    i hwall
    (chosen_pair C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq)
    hsign S0 hS0 z hz

end Feit.CarterPrincipalExtremeFieldQuadraticR21
