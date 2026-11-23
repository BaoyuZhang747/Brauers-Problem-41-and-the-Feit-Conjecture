import Feit.CarterPrincipalSupportedParameterR19
import Feit.CarterPrincipalSL2KernelR19

/-! The order-five principal parameter for the SAME chosen support operator.
The finite rank-one homomorphism and its two root-group range matches remain
explicit model data. Its kernel condition is derived rather than assumed;
construction of that homomorphism from the original reductive model is separate. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalSL2ParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 ParabolicLeviProjectionR13
open SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (longest : StandardLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (i : b.support) (lam : C.levi ∅ →* ℂˣ)
  (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
    (standardWall C longest ∅ i.val))
  (horder : orderOf lam = 5)
  (φ : Matrix.SpecialLinearGroup (Fin 2) k →* G)
  (hupper : (φ.comp upperHom).range = C.rootGroup i.val)
  (hlower : (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val))
  (hN : φ weyl ∈ D.N)

include hBN hproduct hroot pin hG1 htwo hpair horder hupper hlower hN in
theorem parameter_eq_card_of_order_five :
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
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact i.property
    · exact (Finset.notMem_empty a ha).elim
  have hkill := CarterPrincipalSL2KernelR19.kernel_of_order_five
    C longest hBN pin hproduct hroot (standardGeometry C hgeo) i
    φ hupper hlower hN lam hpair horder
  exact CarterPrincipalSupportedParameterR19.parameter_eq_card
    C hBN hproduct hroot pin hgeo hG1 i.val hK lam hkill longest htwo hpair

end Feit.CarterPrincipalSL2ParameterR19
