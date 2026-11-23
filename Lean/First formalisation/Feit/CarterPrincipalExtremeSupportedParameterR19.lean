import Feit.CarterPrincipalExtremeQuadraticR19
import Feit.CarterPositiveSupportUniquenessR16

/-! Identify the parameter of an already chosen positive operator on an
original principal extreme support line. The adapted target and coefficient
unit are derived; the same supplied operator is retained. Only the finite
rank-one model at the selected simple target remains conditional. -/
noncomputable section
open scoped Classical MatrixGroups
namespace Feit.CarterPrincipalExtremeSupportedParameterR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 SL2BruhatCoordinatesR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_target_parameter {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
    (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam)) q)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    let v := chosenWeyl C hBN hroot hgeo longest ∅ (linearCharacterRepresentation lam) q hq
    ∃ w : D.W, ∃ i : b.support,
      w * v * w⁻¹ = standardWall C (standardLongest C longest) ∅ i.val ∧
      ∀ φ : Matrix.SpecialLinearGroup (Fin 2) k →* G,
      (φ.comp upperHom).range = C.rootGroup i.val →
      (φ.comp lowerHom).range = C.rootGroup (P.reflectionPerm i.val i.val) →
      φ weyl ∈ D.N →
      letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
        (hgeo.full b ∅ (Finset.empty_subset _)).normal
      let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
        le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
        (hgeo.full b ∅ (Finset.empty_subset _)).product (linearCharacterRepresentation lam)
      let R := Representation.coind (C.parabolic b ∅).subtype X₀
      ∀ A : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b ∅) X₀
        (C.representative v) →
      ∀ parameter : ℚ, 1 < parameter →
      A.toLinearMap * A.toLinearMap =
        ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1 →
      parameter = (Fintype.card k : ℚ) := by
  let rho := linearCharacterRepresentation lam
  let v := chosenWeyl C hBN hroot hgeo longest ∅ rho q hq
  have hp := chosen_pair C hBN hroot hgeo longest ∅ rho q hq
  letI : Representation.IsIrreducible rho := linearCharacterRepresentation_irreducible lam
  obtain ⟨w, i, hwall, hnorm⟩ :=
    CarterPrincipalExtremeQuadraticR19.exists_target_normalization
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      lam horder q hq hext
  dsimp only
  refine ⟨w, i, hwall, ?_⟩
  intro φ hupper hlower hN
  letI : ((C.radical b ∅).subgroupOf (C.parabolic b ∅)).Normal :=
    (hgeo.full b ∅ (Finset.empty_subset _)).normal
  intro A hA parameter hparameter hquadA
  let X₀ := inflate (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
    le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
    (hgeo.full b ∅ (Finset.empty_subset _)).product rho
  let R := Representation.coind (C.parabolic b ∅).subtype X₀
  obtain ⟨S, hS, _, _, _⟩ := CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
    C hBN hproduct hroot (standardGeometry C hgeo) pin ∅ (Finset.empty_subset _)
    rho v hp (orderOf v) (pow_orderOf_eq_one v)
  let E : Representation.IntertwiningMap R R :=
    coefficientThetaMap (C.parabolic b ∅) (C.levi ∅) (C.radical b ∅)
      le_sup_left le_sup_right (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product rho (C.representative v)
      (representative_mem_normalizer C hBN hroot ∅ rho v hp) S.val hS
  obtain ⟨c, hc, hcard, hquad⟩ := hnorm φ hupper hlower hN S hS z hz
  let B : Representation.IntertwiningMap R R := c • E
  have hEs : E ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b ∅) X₀ (C.representative v) :=
    CarterCoefficientSupportSpaceR16.coefficient_mem (C.parabolic b ∅)
      (C.levi ∅) (C.radical b ∅) le_sup_left le_sup_right
      (hgeo.full b ∅ (Finset.empty_subset _)).disjoint
      (hgeo.full b ∅ (Finset.empty_subset _)).product rho (C.representative v)
      (representative_mem_normalizer C hBN hroot ∅ rho v hp) S hS
  have hBs : B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b ∅) X₀ (C.representative v) := Submodule.smul_mem _ c hEs
  have hquadB : B.toLinearMap * B.toLinearMap =
      (((Fintype.card k : ℚ) : ℂ) - 1) • B.toLinearMap +
        ((Fintype.card k : ℚ) : ℂ) • (1 : Module.End ℂ
          (Representation.coindV (C.parabolic b ∅).subtype X₀)) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F => (F f).val x) hquad
    change (B (B f)).val x = (((Fintype.card k : ℚ) : ℂ) - 1) • (B f).val x +
      ((Fintype.card k : ℚ) : ℂ) • f.val x at hv ⊢
    exact hv
  have hv : v ≠ 1 := by
    intro heq
    have hwall' := hwall
    change w * v * w⁻¹ = _ at hwall'
    simp only [heq, mul_one, mul_inv_cancel] at hwall'
    exact CarterStableWallOutsideParabolicR16.standardWall_ne_one
      C (standardLongest C longest) ∅ (Finset.empty_subset _)
      i.val i.property (Finset.notMem_empty _) hwall'.symm
  exact (CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot (standardGeometry C hgeo) pin ∅ (Finset.empty_subset _)
    rho v hp hv A B hA hBs parameter (Fintype.card k : ℚ)
    hparameter hcard hquadA hquadB).2

end Feit.CarterPrincipalExtremeSupportedParameterR19
