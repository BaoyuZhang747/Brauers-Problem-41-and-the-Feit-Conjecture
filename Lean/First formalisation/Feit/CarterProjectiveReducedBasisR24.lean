import Feit.CarterProjectiveReducedWordsR24
import Mathlib.LinearAlgebra.Basis.SMul

/-! Under the original whole-pair-equals-reflection premise, any supplied
actual reduced-word choice gives a basis of the original intertwiner space.
Its underlying linear maps are exactly the supplied supported operators' words. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveReducedBasisR24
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

theorem exists_basis_of_whole {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hcusp : Cuspidal C J rho)
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (hgen : ∀ r ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T r) 
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C hBN hroot hgeo longest J rho) :
    let geo := standardGeometry C hgeo
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho
    let s := simple C hBN hroot hgeo longest J rho T hT
    let hs := simple_square C hBN hroot hgeo longest J rho T hT
    ∀ words : generated s → List T,
      (∀ w, wordElement s (words w) = w) →
      (∀ w, IsReduced s hs (words w)) →
      ∀ A : T → End (C.parabolic b J) Z,
        (∀ i, A i ∈ supportSpace (C.parabolic b J) Z (C.representative (s i))) →
        (∀ i, A i ≠ 0) →
        ∃ B' : Module.Basis (generated s) ℂ (End (C.parabolic b J) Z),
          ∀ w, (B' w).toLinearMap = word (fun i => (A i).toLinearMap) (words w) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s hs words hword hred A hA hnA
  obtain ⟨B, _, hB⟩ := CarterProjectiveReducedWordsR24.exists_basis_reduced_words
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp T hT hext hgen
  choose hp c hc using (fun w : generated s => hB A hA hnA (words w) (hred w))
  let idx : generated s → {w : D.W // pairStabilizes C J rho w} :=
    fun w => ⟨wordProd s (words w), hp w⟩
  have hinj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    exact (congrArg Subtype.val (hword x)).symm.trans
      ((congrArg Subtype.val hxy).trans (congrArg Subtype.val (hword y)))
  have hg : generated s =
      CarterGammaSimpleFamilyR17.reflectionSubgroup C hBN hroot hgeo longest J rho :=
    (CarterGammaWordMinimumR17.generated_eq C hBN hroot hgeo longest J rho T hT).trans
      (CarterGammaSimpleFamilyR17.generatorSubgroup_eq
        C hBN hroot hgeo longest J hJ rho T hT hext hgen)
  have hsurj : Function.Surjective idx := by
    intro w
    have hm : (w : D.W) ∈ generated s := by
      rw [hg]
      exact (hwhole w).mp w.property
    let v : generated s := ⟨w, hm⟩
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact congrArg (fun x : generated s => (x : D.W)) (hword v)
  let e : generated s ≃ {w : D.W // pairStabilizes C J rho w} :=
    Equiv.ofBijective idx ⟨hinj, hsurj⟩
  refine ⟨(B.reindex e.symm).unitsSMul c, ?_⟩
  intro w
  rw [Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]
  change (c w : ℂ) • (B (idx w)).toLinearMap =
    word (fun i => (A i).toLinearMap) (words w)
  exact (hc w).symm

end Feit.CarterProjectiveReducedBasisR24
