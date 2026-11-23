import Feit.MarkedLowerDualLabelsR6
import Feit.MarkedQuadraticOutsideLabelsR6
import Feit.GreenAllRankCharactersR6
import Feit.OrdinaryExternalProductIrrR6
import Feit.MarkedUnitaryLeviFactorsR6

/-! The marked GU Levi has the actual GL_l(K) outside factor and GU_v(F)
middle factor. The two canonical characters use the original embedding e
and convention psi, at their own factorial levels. Their genuine external
product is pulled back through the proved paired-block Levi equivalence. -/

noncomputable section
namespace Feit.MarkedUnitaryLeviCharactersR6
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 CenteredStandardUnitaryGroupR3
open MarkedUnitaryLeviFactorsR6 QuadraticFiniteFieldTraceOneR2

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
  (commonLevel n) n Lambda mu lam

def outsideCharacter : Irr (Matrix (Fin ell) (Fin ell) K)ˣ := by
  letI : Finite K := finite_extension F K hquad
  letI : Algebra K L := QuadraticScalarFrobeniusR6.embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  exact GreenAllRankCharactersR6.linearFull h hb hJordan hGL K L ell
    (MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom)

def middleCharacter : Irr (standardGU F K hquad mid) :=
  GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e mid
    (MarkedLowerDualLabelsR6.Unitary.middle F L p psi n Lambda mu lam hdom)

def factorsCharacter : Irr ((Matrix (Fin ell) (Fin ell) K)ˣ × standardGU F K hquad mid) := by
  letI : Finite K := finite_extension F K hquad
  exact OrdinaryExternalProductIrrR6.product
    (outsideCharacter h hb hJordan hGL F K L hquad e p psi n Lambda mu lam hdom)
    (middleCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom)

def leviCharacter : Irr (unitaryLevi F K hquad ell mid) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv F K hquad ell mid)
    (factorsCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom)

theorem factorsCharacter_apply
    (g : (Matrix (Fin ell) (Fin ell) K)ˣ × standardGU F K hquad mid) :
    factorsCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom g=
      outsideCharacter h hb hJordan hGL F K L hquad e p psi n Lambda mu lam hdom g.1 *
      middleCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom g.2 := by
  letI : Finite K := finite_extension F K hquad
  exact OrdinaryExternalProductIrrR6.product_apply _ _ _ _

theorem leviCharacter_apply (g : unitaryLevi F K hquad ell mid) :
    leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom g=
      outsideCharacter h hb hJordan hGL F K L hquad e p psi n Lambda mu lam hdom
        (leviEquiv F K hquad ell mid g).1 *
      middleCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
        (leviEquiv F K hquad ell mid g).2 := by
  rw [leviCharacter,VirtualFiberProduct.pullbackIrr_apply,factorsCharacter_apply]

end Feit.MarkedUnitaryLeviCharactersR6
