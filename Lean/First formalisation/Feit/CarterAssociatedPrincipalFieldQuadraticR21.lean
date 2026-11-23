import Feit.CarterTransportedPrincipalFieldQuadraticR21
import Feit.CarterAssociatedCoefficientScalarR17
import Feit.PositiveNormalizationPullbackR19

/-! Return the field-action-derived principal parameter from the associated
standard wall to the SAME original coefficient operator. The carrier map,
target unit and nonzero support scalar are derived. Coordinate/sign data
remain explicit; no finite rank-one map or kernel condition is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAssociatedPrincipalFieldQuadraticR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

include hSimple in
theorem exists_prescribed_normalization {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (F : FieldAction C pin) (hp : orderOf (p : ZMod 5) = 4)
    (hfour : 4 ∣ orderOf F.phi)
    (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
    (w v : D.W) (i : b.support)
    (hwall : w * v * w⁻¹ = standardWall C (standardLongest C longest) ∅ i.val)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam) v)
    (hsign : ∀ j ∈ Gamma C hgeo longest ∅ (linearCharacterRepresentation lam),
      b.IsPos (C.act w j) ↔ b.IsPos j)
    (S0 : (Module.End ℂ (Fin 1 → ℂ))ˣ)
    (hS0 : ∀ (l : C.levi ∅) (x : Fin 1 → ℂ),
      S0.val (linearCharacterRepresentation lam
        (inverseLeviAction (C.levi ∅) (C.representative v)
          (CarterSourceFieldCharacterR15.representative_normalizes
            C hBN hroot ∅ v hpair.1) l) x) =
        linearCharacterRepresentation lam l (S0.val x))
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
      (hgeo.full b ∅ (Finset.empty_subset _)).normal
    let E := coefficientThetaMap (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product
      (linearCharacterRepresentation lam) (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes
        C hBN hroot ∅ v hpair.1) S0.val hS0
    ∃ a : ℂ, PositiveNormalization E.toLinearMap (a, (Fintype.card k : ℚ)) := by
  have hw : C.imageSimple w ∅ = ∅ := by
    simp only [RootCoordinates.imageSimple, Finset.map_empty]
  have hirr : Representation.IsIrreducible (linearCharacterRepresentation lam) :=
    linearCharacterRepresentation_irreducible lam
  have hcusp : Cuspidal C ∅ (linearCharacterRepresentation lam) := by
    intro J hJ
    exact (Finset.not_ssubset_empty J hJ).elim
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  dsimp only
  obtain ⟨hpairTarget, e, he, hi, S, hS, hSp, hne, c, hc, hline⟩ :=
    CarterAssociatedCoefficientScalarR17.exists_nonzero_scalar_conjugate
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) w v hw
      (C.lift w) (C.lift_quotient w) (linearCharacterRepresentation lam)
      hirr hcusp hpair hsign S0 hS0 z hz
  obtain ⟨a, ha⟩ :=
    CarterTransportedPrincipalFieldQuadraticR21.exists_prescribed_normalization
      C hBN hproduct hroot pin hgeo hG1 F hp hfour (standardLongest C longest) htwo
      w hw (C.lift w) (C.lift_quotient w) lam horder i (w * v * w⁻¹) hwall
      hpairTarget S hS
  have hs : (((z ^ C.coxeter.length v : ℚ) : ℂ)) ≠ 0 :=
    Rat.cast_ne_zero.mpr
      (pow_ne_zero _ (CarterOriginalIndexR15.square_root_ne_zero z hz))
  exact PositiveNormalizationPullbackR19.exists_with_parameter
    e.toLinearEquiv _ _ _ c hs hc hline (a, (Fintype.card k : ℚ)) ha

end Feit.CarterAssociatedPrincipalFieldQuadraticR21
