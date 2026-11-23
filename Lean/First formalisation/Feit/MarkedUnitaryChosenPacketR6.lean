import Feit.MarkedUnitaryFixedLiftActionR6
import Feit.MarkedUnitaryRetainedPacketR6
import Feit.MarkedUnitaryDomainReturnsR6

/-! The actual original SU factor preserves the canonical marked packet.
Its fixed constituent gives the ambient norm-one determinant twist; the same
raw coefficient action and original labels derive the paired-Levi twist. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedUnitaryChosenPacketR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryLeviLinesR6 MarkedUnitaryDomainReturnsR6
open MarkedUnitaryTrackedLiftR6 MarkedUnitaryStandardInflationPacketsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinaryCyclicPacketSumR6 DeterminantTorusCharactersR5 DeterminantScalarTorusR5
open StandardUnitaryDeterminantQuotientR3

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

local instance finiteStandard (d : ℕ) : Finite (standardGU F K hquad d) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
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

include hsepGL hsepGU in
theorem chosen_packet (hl : 0<l)
    (b : BKNT.subgroupAutomorphisms (standardSpecialParabolic F K hquad l v))
    (E : ambientActions F K hquad l v)
    (hE : ∀ x, E.val (toGU F K hquad (2*l+v) x)=toGU F K hquad (2*l+v) (b.val x))
    (EP : MulAut (standardParabolic F K hquad l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
    (EL : MulAut (unitaryLevi F K hquad l v))
    (hsquare : ∀ t, standardProjection F K hquad l v (EP t)=EL (standardProjection F K hquad l v t))
    (chi : Irr (standardSU F K hquad (2*l+v)))
    (hchi : Irr.LiesAbove (toGU F K hquad (2*l+v)) chi rho)
    (hfixed : Irr.automorphism b.val chi=chi)
    (theta : Packet (leviSpecial F K hquad l v) Psi) :
    ∃ beta : Packet (leviSpecial F K hquad l v) Psi,
      Irr.automorphism (MarkedUnitaryRetainedPacketR6.lowerAction F K hquad l v b E.val hE EP hEP)
        (packetEquiv F K hquad l v Psi theta).val=(packetEquiv F K hquad l v Psi beta).val := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  obtain ⟨tau,ell,_,hR,hL⟩ := MarkedUnitaryFixedLiftActionR6.same_standard_twist
    F K hquad l v p hl b E hE EP hEP EL hsquare rho Psi chi hchi hfixed
  let t := (scalarCharacters (unitaryUnitsEquiv F L K hquad e)).symm ell
  have hline : unitaryLine F K L hquad e (2*l+v) t=
      ell.comp (determinantHom F K hquad (2*l+v)) := by
    change ((scalarCharacters (unitaryUnitsEquiv F L K hquad e)) t).comp _=_
    rw [MulEquiv.apply_symm_apply]
  have hlevi : leviLine F K L hquad e l v t=ell.comp (leviDet F K hquad l v) := by
    change ((scalarCharacters (unitaryUnitsEquiv F L K hquad e)) t).comp _=_
    rw [MulEquiv.apply_symm_apply]
  have ht : Irr.automorphism
      (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) tau) rho=
      (rho).twist (unitaryLine F K L hquad e (2*l+v) t) := by
    rwa [hline]
  have hc := (coefficients_twist_iff h hb hJordan hGL hGU hsepGL hsepGU
    F K L hquad e p psi n Lambda mu lam hdom tau t).mp ht
  rw [hlevi] at hc
  exact MarkedUnitaryRetainedPacketR6.exists_same_packet
    F K hquad l v b E.val hE EP hEP EL hsquare Psi ell (hL.trans hc) theta

end Feit.MarkedUnitaryChosenPacketR6
