import Feit.MarkedUnitaryPurePairingCoordinatesR6
import Feit.MarkedUnitaryPureHCTwistsR6

/-! The actual pure marked GU all-twist HC multiplicity in the exact
standard determinant-quotient coordinates required by the selector.
The registered universal pure HC identity is used through the derived
actual marked calculation. No all-twist multiplicity premise is supplied.
The original rank and label are retained; actual zero middle rank is explicit.
This theorem makes no mixed-middle claim. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryPureHCSourceR6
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
  (hHC : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi
    h hb ht hJordan hGL hGU)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

section Even
variable (a : ℕ) (ha : 0<a) (Lambda mu : YoungDiagram)
  (lam : UnitaryScalarLabels F L (2*a))
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hzero : middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam=0)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi (2*a) Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi (2*a) Lambda mu lam hdom
local notation "N" => MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v

include ha ht hpieri hmn hsep hHC hzero in
theorem quotient_pairing_even (ell : standardGU F K hquad (2*l+v) ⧸ N →* ℂˣ) :
    characterInnerProduct ((rho).twist (ell.comp (QuotientGroup.mk' N)) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (fun u => Psi (standardProjection F K hquad l v u))) =
      if (rho).twist (ell.comp (QuotientGroup.mk' N))=rho then 1 else 0 := by
  have hla : l=a := MarkedUnitaryPureFoldR6.outsideRank_eq F L a Lambda mu lam hdom hzero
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
  rw [← hline,
    MarkedUnitaryPurePairingCoordinatesR6.pairing_transport F K L hquad e p psi
      h hb hJordan hGL hGU a Lambda mu lam hdom hzero line,
    MarkedUnitaryPurePairingCoordinatesR6.selftwist_iff F K L hquad e p psi
      h hb hJordan hGU a Lambda mu lam hdom line]
  exact MarkedUnitaryPureHCTwistsR6.all_determinant_twists F K L hquad e p psi
    a ha Lambda mu lam hdom hzero h hb ht hpieri hmn hJordan hGL hGU hsep hHC line

end Even

section General
variable (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hocc : ∃o,lam.val o=Lambda)
  (hzero : middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam=0)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "rho" => standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "N" => MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v

include ht hpieri hmn hsep hHC hocc hzero in
theorem quotient_pairing (ell : standardGU F K hquad (2*l+v) ⧸ N →* ℂˣ) :
    characterInnerProduct ((rho).twist (ell.comp (QuotientGroup.mk' N)) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l v)
        (fun u => Psi (standardProjection F K hquad l v u))) =
      if (rho).twist (ell.comp (QuotientGroup.mk' N))=rho then 1 else 0 := by
  have hn : ∃a:ℕ,n=2*a := by
    refine ⟨l,?_⟩
    have hh := rank_balance L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam hdom
    omega
  obtain ⟨a,rfl⟩ := hn
  have hla := MarkedUnitaryPureFoldR6.outsideRank_eq F L a Lambda mu lam hdom hzero
  have hl := outsideRank_pos L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda lam hocc
  have ha : 0<a := by
    change outsideRank L (inverseFrobenius F L) (commonLevel (2*a)) (2*a) Lambda lam=a at hla
    omega
  exact quotient_pairing_even F K L hquad e p psi h hb ht hpieri hmn hJordan hGL hGU
    hsep hHC a ha Lambda mu lam hdom hzero ell

end General
end Feit.MarkedUnitaryPureHCSourceR6
