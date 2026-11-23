import Feit.CarterPrincipalGammaParameterR19
import Feit.CarterFiniteModelGeneratorComparisonR18

/-! Attach the principal anchor to the SAME finite-model normalization tuple
and original positive generator. Actual scalar extension comparison already
identifies their parameters; the geometric span attachment supplies the
rank-one value. Neither the tuple nor the original operator is reselected. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalModelParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open SL2BruhatCoordinatesR19
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (i : b.support) (lam : C.levi ∅ →* ℂˣ)
  (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
    (standardWall C (standardLongest C longest) ∅ i.val))
  (horder : orderOf lam = 5)
  (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))
  (hN : φ weyl ∈ D.N)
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

include hBN hproduct hroot pin hG1 htwo hpair horder hupper hlower hN in
theorem valid_parameter_eq_card (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hspan : Submodule.span ℚ {q} =
      Submodule.span ℚ {relativeRoot C ∅ i.val})
    (t : ND)
    (ht : CarterFiniteModelExtremeDataR18.Valid
      C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
      (linearCharacterRepresentation_irreducible lam) hB hBN hroot hgeo longest
      (Finset.empty_subset _) q hq t)
    (A : Representation.IntertwiningMap R R)
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b ∅) (X₀) (C.representative (chosenWeyl C hBN hroot hgeo longest ∅
        (linearCharacterRepresentation lam) q hq)))
    (parameter : ℚ) (hparameter : 1 < parameter)
    (hquadA : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1) :
    t.2.2.1 = (Fintype.card k : ℚ) ∧ parameter = (Fintype.card k : ℚ) := by
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  have hm := CarterFiniteModelGeneratorComparisonR18.valid_matches
    C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
    (linearCharacterRepresentation_irreducible lam) hB hgeo (Finset.empty_subset _)
    hBN hroot longest hproduct pin q hq t ht A hA parameter hparameter hquadA
  have hp := CarterPrincipalGammaParameterR19.parameter_eq_card
    C hBN hproduct hroot pin hgeo hG1 longest htwo i lam hpair horder
    φ hupper hlower hN q hq hspan A hA parameter hparameter hquadA
  exact ⟨hm.2.trans hp, hp⟩

end Feit.CarterPrincipalModelParameterR19
