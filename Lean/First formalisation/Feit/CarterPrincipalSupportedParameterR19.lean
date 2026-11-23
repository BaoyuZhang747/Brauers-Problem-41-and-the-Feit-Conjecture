import Feit.CarterPrincipalRankOneParameterR19
import Feit.CarterPositiveSupportUniquenessR16

/-! The already chosen positive operator on an actual principal standard-wall
support line has parameter card(k). The coefficient unit is constructed
internally; the chosen operator is retained throughout the comparison.
The finite torus/root-generated intersection kernel remains explicit. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalSupportedParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterPairCoefficientR15 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)
  (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
  (a : I) (hK : insert a ∅ ⊆ b.support) (lam : C.levi ∅ →* ℂˣ)
  (hkill : ∀ t : C.levi ∅,
    (t : G) ∈ C.generatedRoots (C.rootsIn (insert a ∅)) → lam t = 1)
  (longest : StandardLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
  (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
    (standardWall C longest ∅ a))

include hBN hproduct hroot pin hG1 hK hkill htwo hpair in
theorem parameter_eq_card :
    letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
      (hgeo.full b ∅ (Finset.empty_subset _)).normal
    let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product (linearCharacterRepresentation lam)
    let R := Representation.coind (C.parabolic b ∅).subtype X₀
    ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) X₀
        (C.representative (standardWall C longest ∅ a)) →
      ∀ q : ℚ, 1 < q →
      A.toLinearMap * A.toLinearMap =
        ((q : ℂ) - 1) • A.toLinearMap + (q : ℂ) •
          (1 : Module.End ℂ (Representation.coindV (C.parabolic b ∅).subtype X₀)) →
      q = (Fintype.card k : ℚ) := by
  let rho := linearCharacterRepresentation lam
  let w := standardWall C longest ∅ a
  letI : Representation.IsIrreducible rho := linearCharacterRepresentation_irreducible lam
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  dsimp only
  intro A hA q hq hquadA
  let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
    le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
    (hgeo.full b ∅ (Finset.empty_subset _)).product rho
  let R := Representation.coind (C.parabolic b ∅).subtype X₀
  obtain ⟨S, hS, _, _, _⟩ := CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
    C hBN hproduct hroot (standardGeometry C hgeo) pin ∅ (Finset.empty_subset _)
    rho w hpair (orderOf w) (pow_orderOf_eq_one w)
  let E : Representation.IntertwiningMap R R :=
    CarterLocalQuadraticTransferR16.ambient C hgeo ∅ a hK rho hBN hroot w hpair S hS
  obtain ⟨c, _, hquad⟩ := CarterPrincipalRankOneParameterR19.exists_ambient_q
    C hBN hproduct hroot pin hgeo hG1 a hK lam hkill longest htwo hpair S hS
  let B : Representation.IntertwiningMap R R := c • E
  have hEs : E ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b ∅) X₀ (C.representative w) :=
    CarterCoefficientSupportSpaceR16.coefficient_mem (C.parabolic b ∅)
      (C.levi ∅) (C.radical b ∅) le_sup_left le_sup_right
      (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product rho (C.representative w)
      (representative_mem_normalizer C hBN hroot ∅ rho w hpair) S hS
  have hBs : B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b ∅) X₀ (C.representative w) := Submodule.smul_mem _ c hEs
  have hquadB : B.toLinearMap * B.toLinearMap =
      (((Fintype.card k : ℚ) : ℂ) - 1) • B.toLinearMap +
        ((Fintype.card k : ℚ) : ℂ) • (1 : Module.End ℂ
          (Representation.coindV (C.parabolic b ∅).subtype X₀)) := by
    simp only [Rat.cast_natCast]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F => (F f).val x) hquad
    change (B (B f)).val x = ((Fintype.card k : ℂ) - 1) • (B f).val x +
      (Fintype.card k : ℂ) • f.val x at hv ⊢
    exact hv
  have hk : (1 : ℚ) < (Fintype.card k : ℚ) := by exact_mod_cast (Fintype.one_lt_card (α := k))
  have hw : w ≠ 1 :=
    CarterStableWallOutsideParabolicR16.standardWall_ne_one C longest ∅
      (Finset.empty_subset _) a (hK (Finset.mem_insert_self a ∅)) (Finset.notMem_empty a)
  exact (CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot (standardGeometry C hgeo) pin ∅ (Finset.empty_subset _)
    rho w hpair hw A B hA hBs q (Fintype.card k : ℚ) hq hk hquadA hquadB).2

end Feit.CarterPrincipalSupportedParameterR19
