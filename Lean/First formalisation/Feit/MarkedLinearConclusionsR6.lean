import Feit.MarkedLinearOriginalSelectorR6
import Feit.MarkedLinearSourceCoordinatesR6

/-! The canonical marked GL conclusion in the original SL(Fin n).
The selected lower character, its field and the full-stabilizer matched
cover are constructed from the actual induction and packet theorems.
Target perfectness and simplicity are derived from the registered
universal classical input. No multiplicity, field equality or chosen
packet-preserving factor is assumed. The independent geometric-rho
identification remains outside this canonical conclusion. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearConclusionsR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearSourceCoordinatesR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6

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
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hocc : ∃o,lam.val o=Lambda)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom).symm
local notation "rho" => linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)

variable (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)))

local notation "chiB" => VirtualFiberProduct.pullbackIrr (specialEquiv F l v n balance) chi
local notation "hchiB" => (constituent_pullback F l v n balance rho chi).mpr hchi
local notation "etaB" => MarkedLinearOriginalSelectorR6.etaOriginal
  h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chiB hchiB

def betaSource : Irr (sourceParabolic F l v n balance) :=
  sourceCharacter F l v n balance etaB

theorem betaSource_field
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v)) :
    (betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi).field=chi.field := by
  have hbfield := MarkedLinearOriginalSelectorR6.original_field_eq
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc
    chiB hchiB hG hP hN hC hL
  exact (sourceCharacter_field F l v n balance etaB).trans
    (hbfield.symm.trans (VirtualCentralizer.pullbackIrr_field _ _))

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (hn : 3≤n)

include hKL hClassical hn in
theorem marked_conclusion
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
      (betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi).field=chi.field ∧
      ∃ Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F l v n balance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi u) := by
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) F) :=
    (classical_structure F l v n balance hClassical hn).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index l v)) :=
    (classical_structure F l v n balance hClassical hn).2
  intro hOmega hLower
  have hnB : 3≤Fintype.card (Index l v) := by
    have he := balance
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega
  have hl := outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc
  refine ⟨sourceParabolic_proper F l v n balance hl,
    center_le_sourceParabolic F l v n balance,
    betaSource_field h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi hG hP hN hC hL,?_⟩
  obtain ⟨Q,E,hE,htrace⟩ := MarkedLinearOriginalSelectorR6.source_selector
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chiB hchiB
    hKL hnB hG hP hN hC hL hOmega hLower
  exact source_matched F l v n balance chi etaB Q E hE htrace

end Feit.MarkedLinearConclusionsR6
