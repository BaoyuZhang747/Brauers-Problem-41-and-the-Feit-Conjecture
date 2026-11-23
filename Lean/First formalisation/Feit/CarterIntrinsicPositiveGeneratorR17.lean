import Feit.CarterCanonicalExtremeQuadraticR17
import Feit.CarterPositiveSupportUniquenessR16

/-! The positive normalized generator and its rational parameter are intrinsic
to the actual original support line of an extreme Gamma reflection.
The coefficient unit and its positive normalization are constructed internally. -/
noncomputable section
open scoped Classical
namespace Feit.CarterIntrinsicPositiveGeneratorR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16
open CarterPairCoefficientR15 ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_unique_generator {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest J rho) q)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃! t : Representation.IntertwiningMap R R × ℚ,
      t.1 ∈ CarterCoefficientSupportSpaceR16.supportSpace
        (C.parabolic b J) X₀ (C.representative v) ∧
      t.1 ≠ 0 ∧ 1 < t.2 ∧
      t.1.toLinearMap * t.1.toLinearMap =
        ((t.2 : ℂ) - 1) • t.1.toLinearMap +
          (t.2 : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let v := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hp := chosen_pair C hBN hroot hgeo longest J rho q hq
  have hv : v ≠ 1 := by
    obtain ⟨a, ha, hqa⟩ := hq
    subst q
    obtain ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ := ha
    have hw : v = wall C longest base J a :=
      CarterActualWallWeylR17.chosenWeyl_eq_wall C hBN hroot hgeo longest J hJ rho
        base a ⟨haJ, base, hbase, hsquare, hpair, hunequal⟩ hbase hpair.1 hsquare
    rw [hw]
    exact CarterAdmissibleOutsideParabolicR16.wall_ne_one C longest base J a hbase haJ
  let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
  let R := Representation.coind (C.parabolic b J).subtype X₀
  dsimp only
  obtain ⟨S, hS, _, hEne, _⟩ :=
    CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
      C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho v hp
      (orderOf v) (pow_orderOf_eq_one v)
  let E : Representation.IntertwiningMap R R :=
    coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (representative_mem_normalizer C hBN hroot J rho v hp) S.val hS
  have hE : E ≠ 0 := hEne
  have hEs : E ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) X₀ (C.representative v) :=
    CarterCoefficientSupportSpaceR16.coefficient_mem (C.parabolic b J) (C.levi J)
      (C.radical b J) le_sup_left le_sup_right (hgeo.full b J hJ).disjoint
      (hgeo.full b J hJ).product rho (C.representative v)
      (representative_mem_normalizer C hBN hroot J rho v hp) S hS
  obtain ⟨t, ht⟩ := CarterCanonicalExtremeQuadraticR17.exists_positive_normalization
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J hJ rho hirr hcusp q hq hext z hz S hS
  have hnorm : PositiveNormalization E.toLinearMap t := ht
  let A : Representation.IntertwiningMap R R := t.1 • E
  have hAs : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) X₀ (C.representative v) :=
    Submodule.smul_mem _ t.1 hEs
  have hA : A ≠ 0 := smul_ne_zero hnorm.1 hE
  have hquad : A.toLinearMap * A.toLinearMap =
      ((t.2 : ℂ) - 1) • A.toLinearMap +
        (t.2 : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) :=
    hnorm.2.2
  refine ⟨(A, t.2), ⟨hAs, hA, hnorm.2.1, hquad⟩, ?_⟩
  intro B hB
  obtain ⟨hBA, hq⟩ := CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ rho v hp hv
    B.1 A hB.1 hAs B.2 t.2 hB.2.2.1 hnorm.2.1 hB.2.2.2 hquad
  exact Prod.ext hBA hq

end Feit.CarterIntrinsicPositiveGeneratorR17
