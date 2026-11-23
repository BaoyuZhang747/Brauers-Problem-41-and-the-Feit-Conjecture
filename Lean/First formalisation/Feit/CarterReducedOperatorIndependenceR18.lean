import Feit.CarterReducedOperatorWordsR17
import Feit.IntertwiningBasisIndependenceR18

/-! Chosen actual minimum words give linearly independent operators for every
nonzero supported simple family. The choices and reducedness are derived;
the original support basis supplies independence on the full generated group. -/
noncomputable section
open scoped Classical
namespace Feit.CarterReducedOperatorIndependenceR18
open Representation CoinducedSupportEvaluationR16 CoinducedDoubleCosetDecompositionR16
open CoinducedSupportBasisR17 CarterCoefficientSupportSpaceR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 ParabolicLeviProjectionR13
open CarterGammaWordMinimumR17 CarterGammaWordActionR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open FinitePositiveConeGeneratorsR17 CarterSupportBasisComparisonR17
open CoxeterHeckePresentationR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_independent_words {p : ℕ} (hBN : SplitBNAxioms C p)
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
    let hs := simple_square C hBN hroot hgeo longest J rho T hT
    ∃ words : generated s → List T,
      (∀ w, wordElement s (words w) = w ∧ IsReduced s hs (words w)) ∧
      ∀ A : T → End (C.parabolic b J) Z,
        (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
        (∀ i, A i ≠ 0) →
        LinearIndependent ℂ (fun w : generated s =>
          word (fun i => (A i).toLinearMap) (words w)) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s hs
  choose words hword hlength using (fun w : generated s => exists_reduced s hs w)
  have hred (w : generated s) : IsReduced s hs (words w) := by
    change length s hs (wordElement s (words w)) = (words w).length
    rw [hword w]
    exact (hlength w).symm
  refine ⟨words, fun w => ⟨hword w, hred w⟩, ?_⟩
  intro A hA hnA
  obtain ⟨B, _, hB⟩ := CarterReducedOperatorWordsR17.exists_basis_reduced_words
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
  choose hp c hc using (fun w : generated s => hB A hA hnA (words w) (hred w))
  let idx : generated s → {w : D.W // pairStabilizes C J rho w} :=
    fun w => ⟨wordProd s (words w), hp w⟩
  have hinj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    exact (congrArg Subtype.val (hword x)).symm.trans
      ((congrArg Subtype.val hxy).trans (congrArg Subtype.val (hword y)))
  exact IntertwiningBasisIndependenceR18.linearIndependent
    (coind (C.parabolic b J).subtype Z) (coind (C.parabolic b J).subtype Z)
    B idx hinj c (fun w => word (fun i => (A i).toLinearMap) (words w)) hc

end Feit.CarterReducedOperatorIndependenceR18
