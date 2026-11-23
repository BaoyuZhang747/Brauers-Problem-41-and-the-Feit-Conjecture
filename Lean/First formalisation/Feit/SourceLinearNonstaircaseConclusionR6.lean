import Feit.MarkedLinearNonstaircaseInflatedR6
import Feit.SourceLinearCharacterIdentificationR6

/-! Exact universal published U/E2 root registration66808c77.
The original GL character and its actual SL constituent enter explicitly.
The equality with the canonical character is derived, then the already
proved SAME subgroup, lower character, field and full-Aut cover are retained. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearNonstaircaseConclusionR6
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


include hKL hClassical hn in
theorem source_nonstaircase_conclusion
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v)) :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) F) :=
      (classical_structure F l v n balance hClassical hn).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index l v)) :=
      (classical_structure F l v n balance hClassical hn).2
    ∀ (hOmega : BrauerRealisationInput (SourceLinearMatchedCasesR6.cover chiB))
      (hLower : BrauerRealisationInput (SourceLinearMatchedCasesR6.coverLower chiB
        (specialParabolic F l v) etaB)),
      sourceParabolic F l v n balance<⊤ ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)≤sourceParabolic F l v n balance ∧
      (betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n lam hnon chi hchi).field=chi.field ∧
      (∃ theta : Irr (sourceLevi F l v n balance),
        betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n lam hnon chi hchi =
          OrdinarySurjectiveInflationR6.inflate
            (MarkedLinearSourceLeviEquivR6.leviProjection F l v n balance)
            (MarkedLinearSourceLeviEquivR6.leviProjection_surjective F l v n balance) theta) ∧
      ∃ Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F l v n balance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n lam hnon chi hchi u) := by
  exact MarkedLinearNonstaircaseInflatedR6.nonstaircase_inflated_conclusion
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n lam hnon chi hchi
    hKL hClassical hn hG hP hN hC hL

end Feit.SourceLinearNonstaircaseConclusionR6