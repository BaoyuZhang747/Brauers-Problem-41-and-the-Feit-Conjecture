import Feit.MarkedLinearConclusionsR6
import Feit.MarkedLinearOriginalSelectorInflationR6
import Feit.MarkedLinearSourceLeviEquivR6

/-! The SAME selected character on the original SL parabolic is inflated
from an irreducible of its literal block Levi subgroup. The Levi projection
has the actual inclusion as section, and the witness is constructed from
canonical packet membership, with no supplied inflation comparison. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearSourceInflationR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearSourceCoordinatesR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6 MarkedLinearConclusionsR6
open MarkedLinearSourceLeviR6 MarkedLinearSourceLeviEquivR6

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
  (hocc : ∃o,lam.val o=Lambda)

local notation "l" => outsideRank L (scalarFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => (rank_balance L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam hdom).symm
local notation "rho" => linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)

variable (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n lam)))

local notation "chiB" => VirtualFiberProduct.pullbackIrr (specialEquiv F l v n balance) chi
local notation "hchiB" => (constituent_pullback F l v n balance rho chi).mpr hchi
local notation "etaB" => MarkedLinearOriginalSelectorR6.etaOriginal
  h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chiB hchiB


theorem exists_source_inflated_values :
    ∃ theta : Irr (sourceLevi F l v n balance),
      ∀ u : sourceParabolic F l v n balance,
        betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi u=
          theta (MarkedLinearSourceLeviEquivR6.leviProjection F l v n balance u) := by
  obtain ⟨theta,_,hval⟩ := MarkedLinearOriginalSelectorInflationR6.exists_inflated_values
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chiB hchiB
  refine ⟨MarkedLinearSourceLeviEquivR6.leviCharacter F l v n balance theta.val,?_⟩
  intro u
  rw [MarkedLinearSourceLeviEquivR6.leviCharacter_projection]
  have he := sourceCharacter_original F l v n balance etaB
    ((MarkedLinearSourceCoordinatesR6.parabolicEquiv F l v n balance).symm u)
  rw [MulEquiv.apply_symm_apply] at he
  exact he.trans (hval ((MarkedLinearSourceCoordinatesR6.parabolicEquiv F l v n balance).symm u))

theorem exists_source_inflated :
    ∃ theta : Irr (sourceLevi F l v n balance),
      betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi=
        OrdinarySurjectiveInflationR6.inflate
          (MarkedLinearSourceLeviEquivR6.leviProjection F l v n balance)
          (MarkedLinearSourceLeviEquivR6.leviProjection_surjective F l v n balance) theta := by
  obtain ⟨theta,hval⟩ := exists_source_inflated_values
    h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n Lambda mu lam hdom hocc chi hchi
  refine ⟨theta,?_⟩
  apply Irr.ext
  intro u
  rw [OrdinarySurjectiveInflationR6.inflate_apply]
  exact hval u

end Feit.MarkedLinearSourceInflationR6
