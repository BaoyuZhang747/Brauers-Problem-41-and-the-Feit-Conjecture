import Feit.CarterReducedOperatorWordsR17
import Feit.CarterGammaAlternatingMinimumR17

/-! Actual alternating operator words at the full reflection order lie on
the same original support line. Their scalar ratio is a unit; no operator
quadratic or braid relation is required for this projective step. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveOperatorBraidR18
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

theorem exists_scalar {p : ℕ} (hBN : SplitBNAxioms C p)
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
      (∀ i, A i ≠ 0) → ∀ i j : T,
        ∃ c : ℂˣ, word (fun k => (A k).toLinearMap)
            (CoxeterSystem.alternatingWord i j (orderOf (s i * s j))) =
          (c : ℂ) • word (fun k => (A k).toLinearMap)
            (CoxeterSystem.alternatingWord j i (orderOf (s i * s j))) := by
  intro geo
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  intro Z s
  let hs := simple_square C hBN hroot hgeo longest J rho T hT
  obtain ⟨B, _, hword⟩ := CarterReducedOperatorWordsR17.exists_basis_reduced_words
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm
    hstruct hG1Sig hG2Sig J hJ rho hcusp z hz T hT hext hgen
  intro A hA hnA i j
  let m := orderOf (s i * s j)
  have hm : m = orderOf (s j * s i) := by
    dsimp only [m]
    rw [TwoInvolutionAlternatingCollisionR17.reverse_product_eq_inv
      (s i) (s j) (hs i) (hs j), orderOf_inv]
  have hred₁ := CarterGammaAlternatingMinimumR17.alternating_reduced
    C hBN hroot hgeo longest J hJ rho T hT hext hgen i j m (le_refl m)
  have hred₂ := CarterGammaAlternatingMinimumR17.alternating_reduced
    C hBN hroot hgeo longest J hJ rho T hT hext hgen j i m (by rw [← hm])
  obtain ⟨hp₁, c₁, hc₁⟩ := hword A hA hnA _ hred₁
  obtain ⟨hp₂, c₂, hc₂⟩ := hword A hA hnA _ hred₂
  have hprod : wordProd s (CoxeterSystem.alternatingWord i j m) =
      wordProd s (CoxeterSystem.alternatingWord j i m) := by
    change word s (CoxeterSystem.alternatingWord i j m) =
      word s (CoxeterSystem.alternatingWord j i m)
    exact (word_alternating_map s i j m).trans
      ((TwoInvolutionAlternatingCollisionR17.alternating_eq_at_order
        (s i) (s j) (hs i) (hs j)).trans (word_alternating_map s j i m).symm)
  have hindex : (⟨wordProd s (CoxeterSystem.alternatingWord i j m), hp₁⟩ :
      {w : D.W // pairStabilizes C J rho w}) =
        ⟨wordProd s (CoxeterSystem.alternatingWord j i m), hp₂⟩ := Subtype.ext hprod
  have hc : ((c₁ * c₂⁻¹ : ℂˣ) : ℂ) * (c₂ : ℂ) = (c₁ : ℂ) := by
    change (((c₁ * c₂⁻¹) * c₂ : ℂˣ) : ℂ) = (c₁ : ℂ)
    simp only [inv_mul_cancel_right]
  have hline : word (fun k => (A k).toLinearMap)
      (CoxeterSystem.alternatingWord i j m) =
        ((c₁ * c₂⁻¹ : ℂˣ) : ℂ) • word (fun k => (A k).toLinearMap)
          (CoxeterSystem.alternatingWord j i m) := by
    rw [hc₁, hc₂, smul_smul, hc, hindex]
  exact ⟨c₁ * c₂⁻¹, hline⟩

end Feit.CarterProjectiveOperatorBraidR18
