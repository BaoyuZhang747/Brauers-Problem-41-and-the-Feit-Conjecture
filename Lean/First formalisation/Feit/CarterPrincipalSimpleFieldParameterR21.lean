import Feit.CarterSimpleFieldPeriodR21
import Feit.CarterPrincipalSplitTransferKernelR21
import Feit.CarterPrincipalSupportedParameterR19
import Feit.CarterPrincipalSL2KernelR19

/-! In the original simple group, the actual field action supplies a field
degree divisible by four. Transfer then kills the original torus intersection,
and the SAME already chosen positive operator has parameter |k|. No field
cardinality equality, kernel condition or finite SL2 map is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalSimpleFieldParameterR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (F : FieldAction C pin) (hp : orderOf (p : ZMod 5) = 4)
  (hfour : 4 ∣ orderOf F.phi) (longest : StandardLongestChoices C)
  (i : b.support) (lam : C.levi ∅ →* ℂˣ)
  (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
    (standardWall C longest ∅ i.val)) (hlam : orderOf lam = 5)

include hSimple hBN hproduct hroot pin hgeo hG1 F hp hfour hpair hlam in
theorem kernel_of_field_action :
    ∀ t : C.levi ∅,
      (t : G) ∈ C.generatedRoots (C.rootsIn (insert i.val ∅)) → lam t = 1 := by
  obtain ⟨n, _, hcard, _, hn⟩ :=
    CarterSimpleFieldPeriodR21.exists_four_divisible_degree
      C hBN hroot hproduct pin F i.val hfour
  have hpair' : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i) := by
    simpa only [CarterPrincipalSL2KernelR19.standardWall_empty] using hpair
  simpa only [Finset.insert_empty] using
    CarterPrincipalSplitTransferKernelR21.kernel_of_field_card
      C hBN hproduct hroot hgeo pin hG1 n hcard hp hn i lam hpair' hlam

variable (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)

include hSimple hBN hproduct hroot pin hG1 F hp hfour hpair hlam htwo in
theorem parameter_eq_card :
    letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
      (hgeo.full b ∅ (Finset.empty_subset _)).normal
    let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product (linearCharacterRepresentation lam)
    let R := Representation.coind (C.parabolic b ∅).subtype X₀
    ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) X₀
        (C.representative (standardWall C longest ∅ i.val)) →
      ∀ q : ℚ, 1 < q →
      A.toLinearMap * A.toLinearMap =
        ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) •
          (1 : Module.End ℂ (Representation.coindV (C.parabolic b ∅).subtype X₀)) →
      q = (Fintype.card k : ℚ) := by
  have hK : insert i.val ∅ ⊆ b.support := by
    simpa only [Finset.insert_empty, Finset.singleton_subset_iff] using i.property
  exact CarterPrincipalSupportedParameterR19.parameter_eq_card
    C hBN hproduct hroot pin hgeo hG1 i.val hK lam
    (kernel_of_field_action C hBN hproduct hroot pin hgeo hG1
      F hp hfour longest i lam hpair hlam) longest htwo hpair

end Feit.CarterPrincipalSimpleFieldParameterR21
