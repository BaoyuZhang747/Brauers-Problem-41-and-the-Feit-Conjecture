import Feit.MarkedUnitaryMixedHCTwistsR6
import Feit.MarkedUnitaryStandardPacketGeometryR6

/-! Actual original marked GU all-quotient-twist HC multiplicity, with
arbitrary middle rank. The separately registered universal pure and mixed
operator identities enter only through the proved actual marked calculation.
The same original psi/e, character and paired Levi are retained. No htwist,
coefficient, character comparison, or selected conclusion is a premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryMixedHCSourceR6
open CenteredStandardUnitaryGroupR3 StandardUnitaryDeterminantQuotientR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitaryLeviCharactersR6 MarkedUnitaryDomainReturnsR6
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 MarkedScalarLabelsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi
    h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad e p psi
    h hb ht hJordan hGL hGU)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hocc : ∃o,lam.val o=Lambda)
local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "N" => MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v

include ht hpieri hmn hsep hPure hMixed hocc in
theorem quotient_pairing (ell : standardGU F K hquad (2*l+v) ⧸ N →* ℂˣ) :
    characterInnerProduct ((rho).twist (ell.comp (QuotientGroup.mk' N)) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (fun u => Psi (standardProjection F K hquad l v u))) =
      if (rho).twist (ell.comp (QuotientGroup.mk' N))=rho then 1 else 0 := by
  have hl : 0<l := outsideRank_pos L (inverseFrobenius F L) (commonLevel n) n Lambda lam hocc
  have hsurj : Function.Surjective (determinantHom F K hquad (2*l+v)) :=
    determinantHom_surjective F K hquad (2*l+v) (by omega)
  let E := DeterminantRestrictionCountsR4.quotientEquiv
    (determinantHom F K hquad (2*l+v)) hsurj
  let line := ell.comp E.symm.toMonoidHom
  have hline : line.comp (determinantHom F K hquad (2*l+v))=
      ell.comp (QuotientGroup.mk' N) := by
    apply MonoidHom.ext
    intro g
    exact congrArg ell (DeterminantRestrictionCountsR4.quotientEquiv_symm_apply
      (determinantHom F K hquad (2*l+v)) hsurj g)
  rw [← hline]
  exact MarkedUnitaryMixedHCTwistsR6.all_determinant_twists F K L hquad e p psi
    n Lambda mu lam hdom hocc h hb ht hpieri hmn hJordan hGL hGU hsep hPure hMixed line

end Feit.MarkedUnitaryMixedHCSourceR6
