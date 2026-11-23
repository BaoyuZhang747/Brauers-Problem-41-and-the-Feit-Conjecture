import Feit.MarkedLinearChosenPacketR6
import Feit.MarkedLinearOriginalPacketR6
import Feit.PacketSelectorChosenFactorR6

/-! Every original character stabilizer element has a genuinely constructed
parabolic factor preserving the marked lower packet. The actual ambient lift,
generator provenance and quotient squares are retained in the witness. -/

noncomputable section
set_option quotPrecheck false
namespace Feit.MarkedLinearFullPacketFactorR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6 MarkedLinearInflationPacketsR6
open MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6 MarkedLinearTrackedLiftR6
open OrdinaryCyclicPacketSumR6 SelectorAutomorphismGeometryR2
open SelectorStabilizerGeometryR2

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (Matrix.SpecialLinearGroup
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F
    (Index (outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
      (middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)))]

include hsep hKL hPerfect hSimple in
theorem full_packet_factor (hl : 0<l) (hn : 3≤Fintype.card (Index l v))
    (chi : Irr (Matrix.SpecialLinearGroup (Index l v) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi)
    (a : automorphisms chi) :
    ∃ x : Matrix.SpecialLinearGroup (Index l v) F,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic F l v),
        a.val=MulAut.conj x*b.val ∧ Irr.automorphism b.val chi=chi ∧
      ∃ E : ambientActions F l v,
      ∃ hE : ∀ z, E.val (Matrix.SpecialLinearGroup.toGL z)=Matrix.SpecialLinearGroup.toGL (b.val z),
      ∃ EP : MulAut (parabolic F l v), ∃ hEP : ∀ t, (EP t).val=E.val t.val,
      ∃ EL : MulAut (levi F l v),
        (∀ t, leviProjection F l v (EP t)=EL (leviProjection F l v t)) ∧
      ∃ beta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi,
        Irr.automorphism (MarkedLinearRetainedPacketR6.lowerAction F l v b E.val hE EP hEP)
          (packetEquiv F l v Psi theta).val=(packetEquiv F l v Psi beta).val := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index l v) F) := hPerfect
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index l v)) := hSimple
  obtain ⟨x,b,hab,E,hE,EP,hEP,EL,hsquare⟩ :=
    full_tracked_factor F l v p hKL hl hn a.val
  have hx : MulAut.conj x ∈ automorphisms chi := inner_le_automorphisms chi ⟨x,rfl⟩
  have hbfix := (automorphisms chi).mul_mem ((automorphisms chi).inv_mem hx) a.property
  rw [hab,inv_mul_cancel_left] at hbfix
  have hb' : Irr.automorphism b.val chi=chi := hbfix
  obtain ⟨beta,hbeta⟩ := MarkedLinearChosenPacketR6.chosen_packet
    h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom
    hl b E hE EP hEP EL hsquare chi hchi hb' theta
  exact ⟨x,b,hab,hb',E,hE,EP,hEP,EL,hsquare,beta,hbeta⟩

include hsep hKL hPerfect hSimple in
theorem full_original_packet_factor (hl : 0<l) (hn : 3≤Fintype.card (Index l v))
    (chi : Irr (Matrix.SpecialLinearGroup (Index l v) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (theta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi)
    (a : automorphisms chi) :
    ∃ x : Matrix.SpecialLinearGroup (Index l v) F,
      ∃ b : BKNT.subgroupAutomorphisms (specialParabolic F l v),
        a.val=MulAut.conj x*b.val ∧
      ∃ beta : Packet (MarkedLinearInflationPacketsR6.leviSpecial F l v) Psi,
        Irr.automorphism (SelectorStabilizerGeometryR2.restrictionHom (specialParabolic F l v) b)
          (MarkedLinearOriginalPacketR6.originalInflated F l v theta.val)=
            MarkedLinearOriginalPacketR6.originalInflated F l v beta.val := by
  obtain ⟨x,b,hab,_,E,hE,EP,hEP,EL,hsquare,beta,hbeta⟩ :=
    full_packet_factor h hb hJordan hGL hsep F L p psi n Lambda mu lam hdom hKL
      hl hn chi hchi theta a
  exact ⟨x,b,hab,beta,MarkedLinearOriginalPacketR6.original_same_packet
    F l v b E.val hE EP hEP Psi theta beta hbeta⟩

end Feit.MarkedLinearFullPacketFactorR6
