import Feit.CarterPrincipalSL2ParameterR19
import Feit.CarterActualWallWeylR17

/-! Attach the principal rank-one parameter to the SAME canonical Gamma
support label. The simple root belongs to the actual Gamma because its
derived constituent degrees are 1 and card(k). A geometric equality of
root spans then identifies the chosen Weyl element, without assuming a
parameter equality. The finite SL2 model and span attachment remain explicit. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalGammaParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 ParabolicLeviProjectionR13
open CarterGammaCanonicalReflectionR17 SL2BruhatCoordinatesR19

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

include hBN hproduct hroot pin hG1 htwo hpair horder hupper hlower hN in
theorem simple_mem_gamma :
    i.val ∈ Gamma C hgeo longest ∅ (linearCharacterRepresentation lam) := by
  have hK : insert i.val ∅ ⊆ b.support := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact i.property
    · exact (Finset.notMem_empty a ha).elim
  have hsq := CarterStableWallSquareR15.square_eq_one
    C (standardLongest C longest) ∅ (Finset.empty_subset _) i.val i.property
    (Finset.notMem_empty _) hpair.1
  have hkill := CarterPrincipalSL2KernelR19.kernel_of_order_five
    C (standardLongest C longest) hBN pin hproduct hroot (standardGeometry C hgeo) i
    φ hupper hlower hN lam hpair horder
  refine ⟨Finset.notMem_empty _, b, hK, hsq, hpair, ?_⟩
  exact CarterPrincipalRankOneDegreesR19.unequal_degrees
    C hBN hproduct hroot pin hgeo hG1 i.val hK lam
    (standardLongest C longest) htwo hpair hkill

include hBN hproduct hroot pin hG1 htwo hpair horder hupper hlower hN in
theorem chosenWeyl_eq_standardWall (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hspan : Submodule.span ℚ {q} =
      Submodule.span ℚ {relativeRoot C ∅ i.val}) :
    chosenWeyl C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq =
      standardWall C (standardLongest C longest) ∅ i.val := by
  have hi := simple_mem_gamma C hBN hproduct hroot pin hgeo hG1 longest htwo
    i lam hpair horder φ hupper hlower hN
  have hK : insert i.val ∅ ⊆ b.support := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact i.property
    · exact (Finset.notMem_empty a ha).elim
  have hsq := CarterStableWallSquareR15.square_eq_one
    C (standardLongest C longest) ∅ (Finset.empty_subset _) i.val i.property
    (Finset.notMem_empty _) hpair.1
  exact (CarterGammaWeylCovarianceR17.chosenWeyl_eq_of_span_eq
    C hBN hroot hgeo longest ∅ (Finset.empty_subset _)
    (linearCharacterRepresentation lam) q (relativeRoot C ∅ i.val)
    hq ⟨i.val, hi, rfl⟩ hspan).trans
    (CarterActualWallWeylR17.chosenWeyl_eq_wall
      C hBN hroot hgeo longest ∅ (Finset.empty_subset _)
      (linearCharacterRepresentation lam) b i.val hi hK hpair.1 hsq)

include hBN hproduct hroot pin hG1 htwo hpair horder hupper hlower hN in
theorem parameter_eq_card (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hspan : Submodule.span ℚ {q} =
      Submodule.span ℚ {relativeRoot C ∅ i.val}) :
    letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
      (hgeo.full b ∅ (Finset.empty_subset _)).normal
    let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product (linearCharacterRepresentation lam)
    let R := Representation.coind (C.parabolic b ∅).subtype X₀
    ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) X₀
        (C.representative (chosenWeyl C hBN hroot hgeo longest ∅
          (linearCharacterRepresentation lam) q hq)) →
      ∀ parameter : ℚ, 1 < parameter →
      A.toLinearMap * A.toLinearMap =
        ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) •
          (1 : Module.End ℂ (Representation.coindV (C.parabolic b ∅).subtype X₀)) →
      parameter = (Fintype.card k : ℚ) := by
  have hw := chosenWeyl_eq_standardWall C hBN hproduct hroot pin hgeo hG1
    longest htwo i lam hpair horder φ hupper hlower hN q hq hspan
  simpa only [hw] using
    (CarterPrincipalSL2ParameterR19.parameter_eq_card_of_order_five
      C hBN hproduct hroot pin hgeo hG1 (standardLongest C longest) htwo
      i lam hpair horder φ hupper hlower hN)

end Feit.CarterPrincipalGammaParameterR19
