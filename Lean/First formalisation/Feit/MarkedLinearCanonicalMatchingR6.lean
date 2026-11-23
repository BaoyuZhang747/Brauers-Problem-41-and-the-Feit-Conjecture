import Feit.MarkedLinearHCBlockCoordinatesR6

/-! The original marked GL characters supply every coefficient, selftwist
count and coefficient-return hypothesis of actual parabolic packet matching.
For each original determinant-kernel constituent the matched original Levi
constituent has pairing one and exactly the same character field. No new
marked multiplicity, count, return or matching premise remains. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearCanonicalMatchingR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6
open MarkedLinearInflationPacketsR6 OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6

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

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "lower" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom

include ht hs homega hdual hsep hpieri hHC in
theorem exists_matched
    (hocc : ∃o,lam.val o=Lambda)
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v))
    (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho) :
    ∃ beta : Packet (leviSpecial F l v) lower,
      characterInnerProduct (chi.val : MarkedLinearPacketMatchingR6.special F l v → ℂ)
        (inducedCharacterFunction ((parabolic F l v).subgroupOf (MarkedLinearPacketMatchingR6.special F l v))
          (fun u => beta.val (specialProjection F l v
            (intersectionEquiv (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) u))))=1 ∧
        chi.val.field=beta.val.field := by
  have hl := outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc
  exact MarkedLinearPacketMatchingR6.exists_matched F l v hl rho lower
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom hl)
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hl)
    hG hP hN hC hL
    (quotient_return_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom hl hG hL)
    chi

end Feit.MarkedLinearCanonicalMatchingR6
