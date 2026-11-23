import Feit.MarkedLinearHCTwistsR6
import Feit.MarkedLinearPacketReturnsR6

/-! The proved original marked GL all-twist calculation in the literal
block parabolic coordinates and determinant quotient used for packet
matching. All induction, character, determinant and quotient transports
are derived from the actual matrix isomorphisms. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearHCBlockCoordinatesR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearStandardProjectionR6
open MarkedLinearLeviCharactersR6 MarkedLinearPacketReturnsR6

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
local notation "balance" => Eq.symm (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom)
local notation "E" => ambientEquiv F l v n balance
local notation "rho" => ambientCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom
local notation "lower" => leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom

def induced : ambient F l v → ℂ :=
  inducedCharacterFunction (parabolic F l v)
    (fun u => lower (MarkedLinearParabolicProjectionR6.leviProjection F l v u))

theorem induced_apply (g : ambient F l v) :
    induced h hb hJordan hGL F L p psi n Lambda mu lam hdom g =
      MarkedLinearHCExpansionR6.induced F L p psi n h hb hJordan hGL Lambda mu lam hdom (E g) := by
  simp only [induced,leviCharacter,VirtualFiberProduct.pullbackIrr_apply]
  exact induction_transport F l v n balance
    (factorsCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom) g

theorem pullback_twist (ell : Fˣ →* ℂˣ) :
    VirtualFiberProduct.pullbackIrr E
      ((GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
        (linearLabelsEquiv F L p psi n lam)).twist (ell.comp Matrix.GeneralLinearGroup.det)) =
      (rho).twist (ell.comp Matrix.GeneralLinearGroup.det) := by
  apply Irr.ext
  intro g
  simp only [VirtualFiberProduct.pullbackIrr_apply,Irr.twist_apply,MonoidHom.comp_apply,
    ambientCharacter,ambientEquiv_det]

include ht hs homega hdual hsep hpieri hHC in
theorem determinant_pairing (ell : Fˣ →* ℂˣ) :
    characterInnerProduct ((rho).twist (ell.comp Matrix.GeneralLinearGroup.det) : ambient F l v → ℂ)
      (induced h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      if (rho).twist (ell.comp Matrix.GeneralLinearGroup.det)=rho then 1 else 0 := by
  let chi := GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n
    (linearLabelsEquiv F L p psi n lam)
  have hi : Function.Injective (VirtualFiberProduct.pullbackIrr E) := by
    intro a b he
    apply Irr.ext
    intro g
    obtain ⟨x,rfl⟩ := (E).surjective g
    simpa only [VirtualFiberProduct.pullbackIrr_apply] using congrArg (fun z => z x) he
  have hself : (rho).twist (ell.comp Matrix.GeneralLinearGroup.det)=rho ↔
      chi.twist (ell.comp Matrix.GeneralLinearGroup.det)=chi := by
    rw [← pullback_twist h hb hJordan hGL F L p psi n Lambda mu lam hdom ell]
    exact hi.eq_iff
  rw [hself]
  have hfun : ((rho).twist (ell.comp Matrix.GeneralLinearGroup.det) : ambient F l v → ℂ) =
      fun g => chi.twist (ell.comp Matrix.GeneralLinearGroup.det) (E g) := by
    rw [← pullback_twist h hb hJordan hGL F L p psi n Lambda mu lam hdom ell]
    exact funext (VirtualFiberProduct.pullbackIrr_apply E _)
  have hind : induced h hb hJordan hGL F L p psi n Lambda mu lam hdom =
      fun g => MarkedLinearHCExpansionR6.induced F L p psi n h hb hJordan hGL Lambda mu lam hdom (E g) :=
    funext (induced_apply h hb hJordan hGL F L p psi n Lambda mu lam hdom)
  rw [hfun,hind,VirtualFiberProduct.pairing_comp_equiv]
  exact MarkedLinearHCTwistsR6.all_determinant_twists F L p psi n h hb ht Lambda mu lam hdom
    hs homega hdual hJordan hGL hHC hsep hpieri ell

include ht hs homega hdual hsep hpieri hHC in
theorem quotient_pairing
    (hl : 0 < outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam)
    (ell : ambient F l v ⧸ MarkedLinearPacketMatchingR6.special F l v →* ℂˣ) :
    characterInnerProduct
      ((rho).twist (ell.comp (QuotientGroup.mk' (MarkedLinearPacketMatchingR6.special F l v))) : ambient F l v → ℂ)
      (induced h hb hJordan hGL F L p psi n Lambda mu lam hdom) =
      if (rho).twist (ell.comp (QuotientGroup.mk' (MarkedLinearPacketMatchingR6.special F l v)))=rho then 1 else 0 := by
  have hsurj : Function.Surjective (Matrix.GeneralLinearGroup.det : ambient F l v →* Fˣ) := by
    intro u
    exact ⟨MarkedLinearParabolicDeterminantR6.outsideUnit F l v hl u,
      MarkedLinearParabolicDeterminantR6.outsideUnit_det F l v hl u⟩
  let e := DeterminantRestrictionCountsR4.quotientEquiv
    (Matrix.GeneralLinearGroup.det : ambient F l v →* Fˣ) hsurj
  have hline : (ell.comp e.symm.toMonoidHom).comp Matrix.GeneralLinearGroup.det =
      ell.comp (QuotientGroup.mk' (MarkedLinearPacketMatchingR6.special F l v)) := by
    apply MonoidHom.ext
    intro g
    exact congrArg ell (DeterminantRestrictionCountsR4.quotientEquiv_symm_apply
      Matrix.GeneralLinearGroup.det hsurj g)
  simpa only [hline] using determinant_pairing h hb ht hs homega hdual hJordan hGL hsep hpieri
    F L hHC p psi n Lambda mu lam hdom (ell.comp e.symm.toMonoidHom)

end Feit.MarkedLinearHCBlockCoordinatesR6
