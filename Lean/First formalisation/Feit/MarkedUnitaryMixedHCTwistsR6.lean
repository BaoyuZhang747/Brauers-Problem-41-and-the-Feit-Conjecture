import Feit.MarkedUnitaryMixedMultiplicityR6

/-! All determinant twists of the original marked GU character in the
same actual mixed parabolic induction. The pairing is one exactly at
self twists and zero otherwise. The genuine marked coefficient, all
same-psi/rank comparisons and actual positivity are internally proved;
only the registered old universal inputs remain as hypotheses. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryMixedHCTwistsR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonSchurScalarActionR6
open UnitaryCommonCharacterCoordinatesR6 FiniteTorusDualLabelsR3
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryRetainedLiftR6 MarkedUnitaryStandardHCR6
open StandardUnitaryDeterminantQuotientR3 DeterminantTorusCharactersR5
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 MarkedScalarLabelsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hocc : ∃o,lam.val o=Lambda)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
local notation "phi" => inverseFrobenius F L
local notation "l" => outsideRank L phi (commonLevel n) n Lambda lam
local notation "v" => middleRank L phi (commonLevel n) n Lambda mu lam
local notation "N" => 2*l+v
local notation "rho" => MarkedUnitaryDomainReturnsR6.standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => MarkedUnitaryLeviCharactersR6.leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "ind" => inducedCharacterFunction (standardParabolic F K hquad l v)
  (fun g => Psi (standardProjection F K hquad l v g))
local notation "i" => MarkedUnitaryMixedCoefficientR6.upperIndex F L n Lambda mu lam hdom

local instance finiteAmbient (r : ℕ) : Finite (standardGU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hocc hpieri hmn hsep hPure hMixed in
theorem scalar_pairing (c : fixedTorus phi 1) :
    characterInnerProduct
      ((rho).twist (unitaryLine F K L hquad e N
        (unitaryPairing F L p psi 1 Nat.one_pos c)) : _ → ℂ) ind =
      if (rho).twist (unitaryLine F K L hquad e N
        (unitaryPairing F L p psi 1 Nat.one_pos c))=rho then 1 else 0 := by
  let j := scalarIndex F L p psi N N c i
  let line := unitaryLine F K L hquad e N (unitaryPairing F L p psi 1 Nat.one_pos c)
  have htarg := MarkedUnitaryMixedMultiplicityR6.upper_character F K L hquad e p psi
    n Lambda mu lam hdom h hb hJordan hGU
  have htw : character F K L hquad e p psi h hb hJordan hGU N N le_rfl j=(rho).twist line := by
    unfold character j
    rw [labelEquiv_scalar,GreenAllRankActionsR6.unitaryFull_twist]
    exact congrArg (fun chi => Irr.twist chi line) htarg
  by_cases he : (rho).twist line=rho
  · rw [if_pos he,he]
    exact MarkedUnitaryMixedMultiplicityR6.original_pairing_one F K L hquad e p psi
      n Lambda mu lam hdom hocc h hb ht hJordan hGL hGU hsep hPure hMixed hpieri hmn
  · rw [if_neg he]
    have hne : labelEquiv F L p psi N N le_rfl j≠labelEquiv F L p psi N N le_rfl i := by
      intro hv
      apply he
      rw [← htw,← htarg]
      exact congrArg (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e N) hv
    have hz := MarkedUnitaryMixedCoefficientR6.scalar_coefficient_zero F L n Lambda mu lam hdom
      p psi h hb ht c hne
    have hv := MarkedUnitaryMixedMultiplicityR6.pairing_index F K L hquad e p psi
      n Lambda mu lam hdom hocc h hb ht hJordan hGL hGU hsep hPure hMixed j
    rw [htw,hz,mul_zero,mul_zero] at hv
    exact hv

include hocc hpieri hmn hsep hPure hMixed in
theorem determinant_twist_pairing (ell : Characters phi 1 ℂ) :
    characterInnerProduct ((rho).twist (unitaryLine F K L hquad e N ell) : _ → ℂ) ind =
      if (rho).twist (unitaryLine F K L hquad e N ell)=rho then 1 else 0 := by
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  exact scalar_pairing F K L hquad e p psi n Lambda mu lam hdom hocc
    h hb ht hpieri hmn hJordan hGL hGU hsep hPure hMixed c

include hocc hpieri hmn hsep hPure hMixed in
theorem all_determinant_twists (ell : normOneUnits F K hquad →* ℂˣ) :
    characterInnerProduct
      ((rho).twist (ell.comp (determinantHom F K hquad N)) : _ → ℂ) ind =
      if (rho).twist (ell.comp (determinantHom F K hquad N))=rho then 1 else 0 := by
  have hline : unitaryLine F K L hquad e N
      ((unitaryCharactersEquiv F K L hquad e).symm ell)=ell.comp (determinantHom F K hquad N) := by
    change ((unitaryCharactersEquiv F K L hquad e)
      ((unitaryCharactersEquiv F K L hquad e).symm ell)).comp _=_
    rw [MulEquiv.apply_symm_apply]
  simpa only [hline] using determinant_twist_pairing F K L hquad e p psi
    n Lambda mu lam hdom hocc h hb ht hpieri hmn hJordan hGL hGU hsep hPure hMixed
    ((unitaryCharactersEquiv F K L hquad e).symm ell)

end Feit.MarkedUnitaryMixedHCTwistsR6
