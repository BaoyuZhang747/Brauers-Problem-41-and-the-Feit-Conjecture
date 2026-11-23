import Feit.CarterTransportedPrincipalLineR19
import Feit.CarterPrincipalRankOneParameterR19
import Feit.CarterPrincipalSimpleFieldParameterR21
import Feit.CarterOriginalPositiveConjugateR16

/-! The SAME transported principal unit has parameter |k| from the original
simple-group field action. Its transported line and order are derived from
the original character; transfer supplies the kernel. No finite rank-one map,
field-cardinality equality, kernel or quadratic is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterTransportedPrincipalFieldQuadraticR21
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterTransportedPrincipalLineR19
open CarterOriginalPositiveConjugateR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

include hSimple in
theorem exists_prescribed_normalization {p : ℕ} (hBN : SplitBNAxioms C p)
    (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
    {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
    (hgeo : LeviGeometry C) (hG1 : FullToReducedGeometry C)
    (F : FieldAction C pin) (hp : orderOf (p : ZMod 5) = 4)
    (hfour : 4 ∣ orderOf F.phi)
    (longest : StandardLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) longest)
    (w : D.W) (hw : C.imageSimple w ∅ = ∅)
    (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w)
    (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
    (i : b.support) (v : D.W) (hv : v = standardWall C longest ∅ i.val)
    (hpair : pairStabilizes C ∅
      (transportedRho C ∅ ∅ (n : G)
        (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn)
        (linearCharacterRepresentation lam)) v)
    (S : (Module.End ℂ (Fin 1 → ℂ))ˣ)
    (hS : ∀ (l : C.levi ∅) (x : Fin 1 → ℂ),
      S.val ((transportedRho C ∅ ∅ (n : G)
        (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn)
        (linearCharacterRepresentation lam))
        (inverseLeviAction (C.levi ∅) (C.representative v)
          (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot ∅
            (transportedRho C ∅ ∅ (n : G)
              (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn)
              (linearCharacterRepresentation lam)) v hpair) l) x) =
      (transportedRho C ∅ ∅ (n : G)
        (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn)
        (linearCharacterRepresentation lam)) l (S.val x)) :
    let rho' := transportedRho C ∅ ∅ (n : G)
      (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn)
      (linearCharacterRepresentation lam)
    letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
      (hgeo.full b ∅ (Finset.empty_subset _)).normal
    let E := coefficientThetaMap (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product rho' (C.representative v)
      (CarterPairCoefficientR15.representative_mem_normalizer
        C hBN hroot ∅ rho' v hpair) S.val hS
    ∃ c : ℂ, PositiveNormalization E.toLinearMap (c, (Fintype.card k : ℚ)) := by
  subst v
  let lam' := transportedLine C ∅ ∅ (n : G)
    (inverse_levi_mem C hBN hroot ∅ ∅ w hw n hn) lam
  have horder' : orderOf lam' = 5 :=
    (orderOf_transportedLine C hBN hroot ∅ ∅ w hw n hn lam).trans horder
  have hpair' : pairStabilizes C ∅ (linearCharacterRepresentation lam')
      (standardWall C longest ∅ i.val) := hpair
  have hK : insert i.val ∅ ⊆ b.support := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact i.property
    · exact (Finset.notMem_empty a ha).elim
  have hkill := CarterPrincipalSimpleFieldParameterR21.kernel_of_field_action
    C hBN hproduct hroot pin hgeo hG1 F hp hfour longest i lam' hpair' horder'
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  dsimp only
  let E := coefficientThetaMap (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
    le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
    (hgeo.full b ∅ (Finset.empty_subset _)).product
    (linearCharacterRepresentation lam') (C.representative (standardWall C longest ∅ i.val))
    (CarterPairCoefficientR15.representative_mem_normalizer
      C hBN hroot ∅ (linearCharacterRepresentation lam')
      (standardWall C longest ∅ i.val) hpair') S.val hS
  obtain ⟨c, hc, hquad⟩ := CarterPrincipalRankOneParameterR19.exists_ambient_q
    C hBN hproduct hroot pin hgeo hG1 i.val hK lam' hkill longest htwo hpair' S hS
  have hq : (1 : ℚ) < (Fintype.card k : ℚ) := by
    exact_mod_cast (Fintype.one_lt_card (α := k))
  refine ⟨c, hc, hq, ?_⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  have hvalue := congrArg (fun A => (A f).val x) hquad
  change c • (E (c • E f)).val x =
    ((Fintype.card k : ℂ) - 1) • (c • (E f).val x) + (Fintype.card k : ℂ) • f.val x at hvalue
  change c • (E (c • E f)).val x =
    (((Fintype.card k : ℚ) : ℂ) - 1) • (c • (E f).val x) +
      ((Fintype.card k : ℚ) : ℂ) • f.val x
  simpa only [Rat.cast_natCast] using hvalue

end Feit.CarterTransportedPrincipalFieldQuadraticR21
