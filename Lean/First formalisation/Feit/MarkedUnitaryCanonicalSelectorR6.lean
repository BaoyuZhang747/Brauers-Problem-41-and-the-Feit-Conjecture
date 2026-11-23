import Feit.MarkedUnitaryStandardReturnsR6
import Feit.OrdinaryParabolicFullSelectorR6

/-! Conditional actual GU selector: the single new OPEN hypothesis is the
literal all-determinant-twist HC induction multiplicity for the original
canonical rho and original marked Levi psi. It is NOT a literature input.
The selftwist count, coefficient returns, selected packet, multiplicity one,
uniqueness and field equality are derived; the same psi/e and middle zero remain. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryCanonicalSelectorR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryDomainReturnsR6
open MarkedUnitaryStandardPacketGeometryR6 OrdinaryCyclicPacketSumR6
open OrdinaryInductionPacketTotalR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom

local instance finiteAmbient : Fintype (standardGU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact Fintype.ofFinite _
local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
attribute [local instance] ambient_quotient_cyclic parabolic_quotient_cyclic levi_quotient_cyclic
local instance finiteQuotientLines : Fintype
    (standardGU F K hquad (2*l+v) ⧸ MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v →* ℂˣ) := Fintype.ofFinite _

variable (hocc : ∃o,lam.val o=Lambda)
  (htwist : ∀ ell : standardGU F K hquad (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+(middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)) ⧸ MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam) →* ℂˣ,
    characterInnerProduct
      ((standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))) : standardGU F K hquad (2*(outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam)+(middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)) → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))
        (fun t => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
          (standardProjection F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam) t))) =
      if (standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom).twist
        (ell.comp (QuotientGroup.mk' (MarkedUnitaryStandardPacketGeometryR6.special F K hquad (outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) (middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)))) =
        standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom then 1 else 0)

include hocc hsepGL hsepGU htwist

def selectedKernel (chi : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho) : Irr ((standardParabolic F K hquad l v).subgroupOf (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v)) :=
  OrdinaryParabolicPacketSelectorR6.selected (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
    (standardProjection F K hquad l v) (standardProjection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho Psi
    (product_cover F K hquad l v (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedUnitaryStandardReturnsR6.selftwist_card F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc)) htwist chi

theorem selectedKernel_mem (chi : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho) :
    selectedKernel h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi ∈ OrdinaryIntersectionPacketCovarianceR6.packetSet
      (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
      (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v) Psi :=
  OrdinaryParabolicPacketSelectorR6.selected_mem (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
    (standardProjection F K hquad l v) (standardProjection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho Psi
    (product_cover F K hquad l v (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedUnitaryStandardReturnsR6.selftwist_card F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc)) htwist chi

theorem selectedKernel_pairing_one (chi : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho) :
    characterInnerProduct (selectedKernel h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi : (standardParabolic F K hquad l v).subgroupOf (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) → ℂ)
      (fun u => chi.val u.val)=1 :=
  OrdinaryParabolicPacketSelectorR6.selected_pairing_one (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
    (standardProjection F K hquad l v) (standardProjection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho Psi
    (product_cover F K hquad l v (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedUnitaryStandardReturnsR6.selftwist_card F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc)) htwist chi

theorem selectedKernel_unique (chi : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho)
    (eta : Irr ((standardParabolic F K hquad l v).subgroupOf (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))) (heta : eta∈OrdinaryIntersectionPacketCovarianceR6.packetSet
      (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
      (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v) Psi)
    (hpairing : characterInnerProduct (eta : (standardParabolic F K hquad l v).subgroupOf (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) → ℂ) (fun u => chi.val u.val)=1) :
    eta=selectedKernel h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi :=
  OrdinaryParabolicPacketSelectorR6.unique_in_packet (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
    (standardProjection F K hquad l v) (standardProjection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho Psi
    (product_cover F K hquad l v (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedUnitaryStandardReturnsR6.selftwist_card F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc)) htwist chi eta heta hpairing

theorem selectedKernel_field_eq
    (hG : BrauerRealisationInput (standardGU F K hquad (2*l+v)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad l v))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v))
    (hC : BrauerRealisationInput (parabolicSpecial F K hquad l v))
    (hL : BrauerRealisationInput (unitaryLevi F K hquad l v))
    (chi : Packet (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) rho) :
    chi.val.field=(selectedKernel h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom hocc htwist chi).field :=
  OrdinaryParabolicFullSelectorR6.selected_field_eq (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v) (leviSpecial F K hquad l v)
    (standardProjection F K hquad l v) (standardProjection_surjective F K hquad l v)
    (lowerProjection F K hquad l v) (lowerProjection_surjective F K hquad l v)
    (lowerProjection_square F K hquad l v) rho Psi
    (product_cover F K hquad l v (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc))
    (MarkedUnitaryStandardReturnsR6.selftwist_card F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc)) htwist chi hG hP hN hC hL
    (MarkedUnitaryStandardReturnsR6.quotient_return_iff F K hquad h hb hJordan hGL hGU hsepGL hsepGU
      L e p psi n Lambda mu lam hdom (outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc) hG hL)

end Feit.MarkedUnitaryCanonicalSelectorR6
