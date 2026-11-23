import Feit.CarterPrincipalExtremeSupportedParameterR19
import Feit.CarterFiniteModelGeneratorComparisonR18

/-! The parameter of the SAME finite-model tuple and the SAME original
positive generator is card(k), conditionally on the finite rank-one model
at one geometrically derived adapted target. No span, standard-wall pair
or parameter identification is required from the caller. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalExtremeModelParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open SL2BruhatCoordinatesR19
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
  (phi : MulAut G) (n0 : G)
  (Xi : Representation ℂ (carrier phi (C.levi ∅) n0) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom phi (C.levi ∅) n0 l) =
      linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput (carrier phi (C.levi ∅) n0))

local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
  (linearCharacterRepresentation_irreducible lam) hB hgeo (Finset.empty_subset _)
local notation "X₀" => MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (hgeo.full b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

include hBN hroot htwo hunramified hequal pin hproduct hcomm hG1 hG2 horder in
theorem exists_target_parameters (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hextreme : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam)) q)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ w : D.W, ∃ i : b.support,
      w * chosenWeyl C hBN hroot hgeo longest ∅
        (linearCharacterRepresentation lam) q hq * w⁻¹ =
          standardWall C (standardLongest C longest) ∅ i.val ∧
      ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →* G,
      (φ.comp upperHom).range = C.rootGroup i.val →
      (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val) →
      φ weyl ∈ D.N →
      ∀ t : ND,
      CarterFiniteModelExtremeDataR18.Valid
        C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
        (linearCharacterRepresentation_irreducible lam) hB hBN hroot hgeo longest
        (Finset.empty_subset _) q hq t →
      ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b ∅) (X₀) (C.representative (chosenWeyl C hBN hroot hgeo longest ∅
          (linearCharacterRepresentation lam) q hq)) →
      ∀ parameter : ℚ, 1 < parameter →
      A.toLinearMap * A.toLinearMap =
        ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1 →
      t.2.2.1 = (Fintype.card k : ℚ) ∧ parameter = (Fintype.card k : ℚ) := by
  obtain ⟨w, i, hwall, hparameter⟩ :=
    CarterPrincipalExtremeSupportedParameterR19.exists_target_parameter
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      lam horder q hq hextreme z hz
  refine ⟨w, i, hwall, ?_⟩
  intro φ hupper hlower hN t ht A hA parameter hp hquadA
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  have hm := CarterFiniteModelGeneratorComparisonR18.valid_matches
    C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
    (linearCharacterRepresentation_irreducible lam) hB hgeo (Finset.empty_subset _)
    hBN hroot longest hproduct pin q hq t ht A hA parameter hp hquadA
  have hc := hparameter φ hupper hlower hN A hA parameter hp hquadA
  exact ⟨hm.2.trans hc, hc⟩

end Feit.CarterPrincipalExtremeModelParameterR19
