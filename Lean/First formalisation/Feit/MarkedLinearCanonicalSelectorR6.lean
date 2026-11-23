import Feit.MarkedLinearCanonicalMatchingR6
import Feit.OrdinaryParabolicFullSelectorR6

/-! The actual marked GL source characters select a literal constituent on
the original parabolic inside the determinant kernel. Its packet membership,
restriction multiplicity one, uniqueness in that packet, and exact field
equality are derived from the proved canonical all-twist calculation and
coefficient returns. No marked multiplicity or selection input is supplied. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearCanonicalSelectorR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6
open MarkedLinearInflationPacketsR6 OrdinaryCyclicPacketSumR6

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


local instance finiteAmbient : Fintype (ambient F l v) := Fintype.ofFinite _
attribute [local instance] MarkedLinearPacketMatchingR6.ambient_quotient_cyclic
  MarkedLinearPacketMatchingR6.parabolic_quotient_cyclic
  MarkedLinearPacketMatchingR6.levi_quotient_cyclic
local instance finiteQuotientLines : Fintype
    (ambient F l v ⧸ MarkedLinearPacketMatchingR6.special F l v →* ℂˣ) := Fintype.ofFinite _

variable (hocc : ∃o,lam.val o=Lambda)

def selectedKernel (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho) :
    Irr ((parabolic F l v).subgroupOf (MarkedLinearPacketMatchingR6.special F l v)) :=
  OrdinaryParabolicPacketSelectorR6.selected
    (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
    (leviProjection F l v) (leviProjection_surjective F l v)
    (specialProjection F l v) (specialProjection_surjective F l v)
    (specialProjection_square F l v) rho lower
    (MarkedLinearPacketMatchingR6.product_cover F l v
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)) chi

theorem selectedKernel_mem
    (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho) :
    selectedKernel h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi ∈
      OrdinaryIntersectionPacketCovarianceR6.packetSet
      (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
      (specialProjection F l v) (specialProjection_surjective F l v) lower :=
  OrdinaryParabolicPacketSelectorR6.selected_mem
    (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
    (leviProjection F l v) (leviProjection_surjective F l v)
    (specialProjection F l v) (specialProjection_surjective F l v)
    (specialProjection_square F l v) rho lower
    (MarkedLinearPacketMatchingR6.product_cover F l v
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)) chi

theorem selectedKernel_pairing_one
    (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho) :
    characterInnerProduct
      (selectedKernel h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi :
        (parabolic F l v).subgroupOf (MarkedLinearPacketMatchingR6.special F l v) → ℂ)
      (fun u => chi.val u.val) = 1 :=
  OrdinaryParabolicPacketSelectorR6.selected_pairing_one
    (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
    (leviProjection F l v) (leviProjection_surjective F l v)
    (specialProjection F l v) (specialProjection_surjective F l v)
    (specialProjection_square F l v) rho lower
    (MarkedLinearPacketMatchingR6.product_cover F l v
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)) chi

theorem selectedKernel_unique
    (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho)
    (eta : Irr ((parabolic F l v).subgroupOf (MarkedLinearPacketMatchingR6.special F l v)))
    (heta : eta ∈ OrdinaryIntersectionPacketCovarianceR6.packetSet
      (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
      (specialProjection F l v) (specialProjection_surjective F l v) lower)
    (hpairing : characterInnerProduct
      (eta : (parabolic F l v).subgroupOf (MarkedLinearPacketMatchingR6.special F l v) → ℂ)
      (fun u => chi.val u.val) = 1) :
    eta = selectedKernel h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi :=
  OrdinaryParabolicPacketSelectorR6.unique_in_packet
    (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
    (leviProjection F l v) (leviProjection_surjective F l v)
    (specialProjection F l v) (specialProjection_surjective F l v)
    (specialProjection_square F l v) rho lower
    (MarkedLinearPacketMatchingR6.product_cover F l v
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)) chi eta heta hpairing

theorem selectedKernel_field_eq
    (hG : BrauerRealisationInput (ambient F l v))
    (hP : BrauerRealisationInput (parabolic F l v))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F l v))
    (hC : BrauerRealisationInput (parabolicSpecial F l v))
    (hL : BrauerRealisationInput (levi F l v))
    (chi : Packet (MarkedLinearPacketMatchingR6.special F l v) rho) :
    chi.val.field = (selectedKernel h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi).field :=
  OrdinaryParabolicFullSelectorR6.selected_field_eq
    (parabolic F l v) (MarkedLinearPacketMatchingR6.special F l v) (leviSpecial F l v)
    (leviProjection F l v) (leviProjection_surjective F l v)
    (specialProjection F l v) (specialProjection_surjective F l v)
    (specialProjection_square F l v) rho lower
    (MarkedLinearPacketMatchingR6.product_cover F l v
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (selftwist_card h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedLinearHCBlockCoordinatesR6.quotient_pairing
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc)) chi hG hP hN hC hL
    (quotient_return_iff h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
      (outsideRank_pos L (scalarFrobenius F L) (commonLevel n) n Lambda lam hocc) hG hL)

end Feit.MarkedLinearCanonicalSelectorR6
