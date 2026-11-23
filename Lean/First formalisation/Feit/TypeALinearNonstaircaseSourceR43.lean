import Feit.SourceLinearNonstaircaseConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The original linear nonstaircase character at prescribed outer B

Reuse the retained actual published-rho identification, componentwise
transpose and marked-parabolic construction. The same constructed matched
witness supplies the prescribed-B source conclusion. The exact lower field
is derived from the native literal lower-character trace through its
surjective subgroup equivalence, then preserved under full-preimage
restriction. Universal Brauer realization is established finite-character
background; no original character comparison, field equality, selected
lower character or branch realization is an input.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALinearNonstaircaseSourceR43
open MarkedLinearNonstaircaseConclusionR6 MarkedLinearSourceLeviR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearSourceCoordinatesR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedLinearSourceCharacterInterfaceR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 3≤n) (alpha : LinearScalarLabels F L n)
  (hnonSource : ∃o,∀a,alpha.val o≠StaircaseYoungDiagramsR2.staircase a)
  (originalRho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
  (hrho : originalRho=U.character n (by omega) alpha)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F))
  (hchiSource : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi originalRho)

local notation "lam" => ScalarLabelTransposeR6.transpose
  L (scalarFrobenius F L) (commonLevel n) n alpha
local notation "hnon" => (ScalarLabelTransposeR6.occurring_nonstaircase_iff
  L (scalarFrobenius F L) (commonLevel n) n alpha).mpr hnonSource
local notation "hchi" => (SourceLinearCharacterIdentificationR6.original_constituent_iff
  h hb hJordan hGL F L p psi U hE2 n (by omega) alpha originalRho hrho chi).mp hchiSource
local notation "Lambda" => MarkedNonstaircaseChoiceR6.upper
  L (scalarFrobenius F L) (commonLevel n) n lam hnon
local notation "mu" => MarkedNonstaircaseChoiceR6.lower
  L (scalarFrobenius F L) (commonLevel n) n lam hnon
local notation "hdom" => MarkedNonstaircaseChoiceR6.domino
  L (scalarFrobenius F L) (commonLevel n) n lam hnon
local notation "hocc" => MarkedNonstaircaseChoiceR6.occurs
  L (scalarFrobenius F L) (commonLevel n) n lam hnon

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom).symm
local notation "rho" => linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)

local notation "chiB" => VirtualFiberProduct.pullbackIrr (specialEquiv F l v n balance) chi
local notation "hchiB" => (constituent_pullback F l v n balance rho chi).mpr hchi
local notation "etaB" => MarkedLinearOriginalSelectorR6.etaOriginal
  h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chiB hchiB

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)


include ht hs homega hdual hGL hsep hpieri hHC hE2 hn hnonSource hrho hchiSource hKL hClassical in
theorem prescribed_source_data
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (B : Subgroup (MulAut (Matrix.SpecialLinearGroup (Fin n) F) ⧸ innerAutomorphisms (Matrix.SpecialLinearGroup (Fin n) F)))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.realization.automorphismStabilizer.map (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))) :
    ∃ Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F) chi.realization
        (B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))),
      Q.pair.alpha.field = chi.field := by
  have hnative := SourceLinearNonstaircaseConclusionR6.source_nonstaircase_conclusion
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi U hE2 n hn alpha hnonSource originalRho hrho chi hchiSource hKL hClassical
      (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
  obtain ⟨_hproper, _hcenter, hbeta, _hinflation, P, E, _hE, htrace⟩ :=
    hnative (hBrauer _) (hBrauer _)
  have hPField : P.pair.alpha.field = chi.field := by
    change characterField P.pair.alpha.character = chi.field
    rw [← characterField_comp_eq_of_surjective P.pair.alpha.character E E.surjective]
    rw [show P.pair.alpha.character ∘ E = _ from funext htrace]
    exact hbeta
  let D := B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))
  have hD : D ≤ automorphisms chi := by
    intro b hb
    apply (Irr.automorphism_eq_self_iff b chi).mpr
    have hfixed := ((chi.realization.outer_subgroup_le_stabilizer_image_iff B).mp hB) hb
    intro x
    simpa only [Irr.realization_character] using hfixed x
  let Q := P.restrictTo D hD (TypeASourceTransportR43.inner_mem_outer_preimage B)
  have hQField : Q.pair.alpha.field = P.pair.alpha.field :=
    P.pair.restrict_alpha_field (P.fullActionPreimage D)
      (P.normal_le_fullActionPreimage D (TypeASourceTransportR43.inner_mem_outer_preimage B))
  exact ⟨Q, hQField.trans hPField⟩

end Feit.TypeALinearNonstaircaseSourceR43
