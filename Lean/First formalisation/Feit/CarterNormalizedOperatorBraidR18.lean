import Feit.CarterReducedOperatorWordsR17
import Feit.CarterGammaAlternatingMinimumR17
import Feit.HeckeIndexedAlternatingLinesR18
import Feit.CarterProjectiveOperatorBraidR18
import Feit.HeckeEndAlternatingLinesR18

/-! Honest alternating relations for the SAME actual normalized support
operators. Both words are globally reduced by the actual Gamma geometry;
their projective relation follows from one support basis, then positivity
removes its scalar. No operator braid or projective relation is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterNormalizedOperatorBraidR18
open Representation CoinducedSupportEvaluationR16 CarterCoefficientSupportSpaceR16
open CoinducedSupportBasisR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 ParabolicLeviProjectionR13
open CarterGammaWordMinimumR17 InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 CoxeterHeckePresentationR2
open CarterGammaAlternatingNormalFormsR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem alternating_eq {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
    (hcusp : Cuspidal C J rho) (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ))
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    ∀ A : T → End (C.parabolic b J) Z,
      (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
      (∀ i, A i ≠ 0) → ∀ param : T → ℚ,
      (∀ i, 1 < param i) →
      (∀ i, (A i).toLinearMap * (A i).toLinearMap =
        ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) • 1) →
      (∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]) → ∀ i j : T,
        word (fun k => (A k).toLinearMap)
            (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
          word (fun k => (A k).toLinearMap)
            (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))) ∧
        (¬Even (orderOf (s i * s j)) → param i = param j) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s A hA hnA param hparam hquad hind i j
  have hraw : ∃ c : ℂˣ,
      word (fun k => (A k).toLinearMap)
          (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
        (c : ℂ) • word (fun k => (A k).toLinearMap)
          (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))) :=
    CarterProjectiveOperatorBraidR18.exists_scalar
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
      hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen A hA hnA i j
  exact HeckeEndAlternatingLinesR18.alternating_eq
    (fun k => (A k).toLinearMap) param hparam hquad hind i j
    (orderOf (s i * s j)) hraw

end Feit.CarterNormalizedOperatorBraidR18
