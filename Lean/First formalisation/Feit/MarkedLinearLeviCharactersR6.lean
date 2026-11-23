import Feit.MarkedLowerDualLabelsR6
import Feit.GreenAllRankCharactersR6
import Feit.OrdinaryExternalProductIrrR6
import Feit.MarkedLinearLeviFactorsR6

/-! The literal marked GL Levi character, constructed from the two actual
lower labels at their own levels using the same psi. Both outside factors
are the same canonical irreducible; the middle factor allows rank zero.
No induction, coefficient, selftwist or return premise is used. -/

noncomputable section
namespace Feit.MarkedLinearLeviCharactersR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam

def outsideCharacter : Irr (Matrix (Fin ell) (Fin ell) F)ˣ :=
  GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L ell
    (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom)

def middleCharacter : Irr (Matrix (Fin mid) (Fin mid) F)ˣ :=
  GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L mid
    (MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom)

def factorsCharacter : Irr (Factors F ell mid) :=
  OrdinaryExternalProductIrrR6.product
    (outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom)
    (OrdinaryExternalProductIrrR6.product
      (middleCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom)
      (outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom))

def leviCharacter : Irr (levi F ell mid) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv F ell mid)
    (factorsCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom)

theorem factorsCharacter_apply (g : Factors F ell mid) :
    factorsCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom g=
      outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom g.1 *
      middleCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom g.2.1 *
      outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom g.2.2 := by
  rcases g with ⟨a,b,c⟩
  simp only [factorsCharacter,OrdinaryExternalProductIrrR6.product_apply,mul_assoc]

theorem leviCharacter_apply (g : levi F ell mid) :
    leviCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom g=
      outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom (leviEquiv F ell mid g).1 *
      middleCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom (leviEquiv F ell mid g).2.1 *
      outsideCharacter h hb hJordan hGL F L p psi n Lambda mu lam hdom (leviEquiv F ell mid g).2.2 := by
  rw [leviCharacter,VirtualFiberProduct.pullbackIrr_apply,factorsCharacter_apply]

end Feit.MarkedLinearLeviCharactersR6
