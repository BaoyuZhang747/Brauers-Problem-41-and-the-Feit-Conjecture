import Feit.MarkedUnitaryChosenPacketR6
import Feit.MarkedUnitaryOriginalPacketR6
import Feit.PacketSelectorChosenFactorR6

/-! Full original SU character stabilizer factors preserve the SAME
original inflated marked Levi constituent packet. The field-map correction
and actual ambient lift are derived, with the precise old KL guards visible. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedUnitaryFullPacketFactorR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryDomainReturnsR6
open MarkedUnitaryTrackedLiftR6 MarkedUnitaryStandardInflationPacketsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinaryCyclicPacketSumR6 SelectorAutomorphismGeometryR2
open SelectorStabilizerGeometryR2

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

local instance finiteSpecial (d : ℕ) : Finite (standardSU F K hquad d) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (a b : ℕ) : Finite (unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad
    (2 * outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam +
      middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam))]

include hsepGL hsepGU hKL hPerfect hSimple in
theorem full_original_packet_factor (hl : 0<l) (hn : 3≤2*l+v)
    (chi : Irr (standardSU F K hquad (2*l+v)))
    (hchi : Irr.LiesAbove (toGU F K hquad (2*l+v)) chi rho)
    (theta : Packet (leviSpecial F K hquad l v) Psi) (a : automorphisms chi) :
    ∃ x : standardSU F K hquad (2*l+v),
      ∃ b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v),
        a.val=MulAut.conj x*b.val ∧
      ∃ beta : Packet (leviSpecial F K hquad l v) Psi,
        Irr.automorphism (SelectorStabilizerGeometryR2.restrictionHom (standardSpecialParabolic F K hquad l v) b)
          (MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v theta.val)=
            MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v beta.val := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Group.IsPerfect (standardSU F K hquad (2*l+v)) := hPerfect
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*l+v)) := hSimple
  obtain ⟨x,b,hab,E,hE,EP,hEP,EL,hsquare⟩ :=
    full_tracked_factor F K hquad l v p hKL hl hn a.val
  have hx : MulAut.conj x ∈ automorphisms chi := inner_le_automorphisms chi ⟨x,rfl⟩
  have hbfix := (automorphisms chi).mul_mem ((automorphisms chi).inv_mem hx) a.property
  rw [hab,inv_mul_cancel_left] at hbfix
  have hb' : Irr.automorphism b.val chi=chi := hbfix
  obtain ⟨beta,hbeta⟩ := MarkedUnitaryChosenPacketR6.chosen_packet
    h hb hJordan hGL hGU hsepGL hsepGU F K L hquad e p psi n Lambda mu lam hdom
    hl b E hE EP hEP EL hsquare chi hchi hb' theta
  exact ⟨x,b,hab,beta,MarkedUnitaryOriginalPacketR6.original_same_packet
    F K hquad l v b E.val hE EP hEP Psi theta beta hbeta⟩

end Feit.MarkedUnitaryFullPacketFactorR6
