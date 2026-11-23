import Feit.MarkedLinearFixedLiftActionR6
import Feit.MarkedLinearRetainedPacketR6
import Feit.MarkedLinearDomainReturnsR6

/-! The chosen original SL factor preserves the genuine marked inflation
packet. Fixedness of its constituent first gives an ambient determinant
twist; the same field/graph action and actual marked labels then give the
Levi twist. No packet preservation, canonical character covariance, or target
multiplicity is an input. The previously constructed lift squares stay visible. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedLinearChosenPacketR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearInflationPacketsR6
open MarkedLinearLeviCharactersR6 MarkedLinearLeviActionFactorsR6
open MarkedLinearPacketReturnsR6 MarkedLinearTrackedLiftR6
open OrdinaryCyclicPacketSumR6 DeterminantTorusCharactersR5

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom

include hsep in
theorem chosen_packet (hl : 0<l)
    (b : BKNT.subgroupAutomorphisms (specialParabolic F l v))
    (E : ambientActions F l v)
    (hE : ∀ x, E.val (Matrix.SpecialLinearGroup.toGL x)=Matrix.SpecialLinearGroup.toGL (b.val x))
    (EP : MulAut (parabolic F l v)) (hEP : ∀ t, (EP t).val=E.val t.val)
    (EL : MulAut (levi F l v))
    (hsquare : ∀ t, leviProjection F l v (EP t)=EL (leviProjection F l v t))
    (chi : Irr (Matrix.SpecialLinearGroup (Index l v) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (hfixed : Irr.automorphism b.val chi=chi)
    (theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi) :
    ∃ beta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi,
      Irr.automorphism (MarkedLinearRetainedPacketR6.lowerAction F l v b E.val hE EP hEP)
        (packetEquiv F l v Psi theta).val=(packetEquiv F l v Psi beta).val := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  obtain ⟨s,ell,_,hR,hL⟩ := MarkedLinearFixedLiftActionR6.same_standard_twist
    F l v p hl b E hE EP hEP EL hsquare rho Psi chi hchi hfixed
  let t := (linearCharactersEquiv F L).symm ell
  have hline : linearLine F L (Index l v) t=ell.comp Matrix.GeneralLinearGroup.det := by
    change ((linearCharactersEquiv F L) t).comp Matrix.GeneralLinearGroup.det=_
    rw [MulEquiv.apply_symm_apply]
  have hlevi : leviLine F L l v t=
      ell.comp (Matrix.GeneralLinearGroup.det.comp (levi F l v).subtype) := by
    change (linearLine F L (Index l v) t).comp (levi F l v).subtype=_
    rw [hline]
    rfl
  have ht : Irr.automorphism s.val rho=(rho).twist (linearLine F L (Index l v) t) := by
    rwa [hline]
  have hc := (MarkedLinearDomainReturnsR6.standard_twist_iff
    h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom s t).mp ht
  rw [hlevi] at hc
  exact MarkedLinearRetainedPacketR6.exists_same_packet
    F l v b E.val hE EP hEP EL hsquare Psi ell (hL.trans hc) theta

end Feit.MarkedLinearChosenPacketR6
