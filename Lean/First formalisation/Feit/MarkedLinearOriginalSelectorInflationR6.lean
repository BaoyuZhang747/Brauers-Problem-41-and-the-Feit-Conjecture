import Feit.MarkedLinearOriginalSelectorR6

/-! The constructed original marked selector is literally the inflation
of an actual Levi restriction constituent. Its witness comes from the proved
canonical packet membership, and its values use the actual original projection.
Neither an inflation comparison nor a constituent witness is an input. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedLinearOriginalSelectorInflationR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6
open MarkedLinearInflationPacketsR6 OrdinaryCyclicPacketSumR6
open OrdinaryKernelSubgroupCoordinatesR6 MarkedLinearOriginalSelectorR6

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
local notation "Psi" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom

variable (hocc : ∃o,lam.val o=Lambda)
  (chi : Irr (Matrix.SpecialLinearGroup
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)) F))
  (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom))

theorem exists_inflated :
    ∃ theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi,
      etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi =
        MarkedLinearOriginalPacketR6.originalInflated F l v theta.val := by
  obtain ⟨theta,htheta⟩ := MarkedLinearCanonicalSelectorR6.selectedKernel_mem
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc
    (kernelPacket h hb hJordan hGL F L p psi n Lambda mu lam hdom chi hchi)
  refine ⟨theta,?_⟩
  exact congrArg (originalCharacter Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker F (Index l v)) (parabolic F l v)) htheta.symm

theorem exists_inflated_values :
    ∃ theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi,
      etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi =
        MarkedLinearOriginalPacketR6.originalInflated F l v theta.val ∧
      ∀ u : specialParabolic F l v,
        etaOriginal h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi u =
          theta.val (specialProjection F l v (MarkedLinearOriginalPacketR6.originalEquiv F l v u)) := by
  obtain ⟨theta,he⟩ := exists_inflated h hb ht hs homega hdual hJordan hGL hsep hpieri
    F L hHC p psi n Lambda mu lam hdom hocc chi hchi
  refine ⟨theta,he,?_⟩
  intro u
  rw [he,MarkedLinearOriginalPacketR6.originalInflated_pullback,
    VirtualFiberProduct.pullbackIrr_apply,OrdinarySurjectiveInflationR6.inflate_apply]

end Feit.MarkedLinearOriginalSelectorInflationR6
