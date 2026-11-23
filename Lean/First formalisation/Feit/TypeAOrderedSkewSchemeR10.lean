import Feit.TypeAProductCorrectedFixedR10
import Feit.TypeAProjectiveDualWordR9
import Feit.TypeAPrimeGraphWrapSchemeR10
import Feit.TypeAOriginalOrderedFrameSquareR10
import Feit.ConstantSkewSpecialLinearLangR8

/-! The ordered corrected product is the literal original skew endomorphism.
Its closing arrow keeps the full ordered-norm and graph defect. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedSkewSchemeR10
open TypeAOrderedFrameReturnR10 TypeAOriginalOrderedFrameSquareR10
open TypeAPrimeGraphWrapChartsR9 CycleFactorReversalR9
open TypeAProductSpecialPointsR10 HomogeneousQuotientSkewWordR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (r k : ℕ) (b epsilon : Bool)
  (Y : GeneralLinearGroup I L)
local notation "G" => specialScheme L I
local notation "S" => SpecialLinearPrimePowerDefectR8.sigma L I p k (r+1) b epsilon Y
local notation "W" => End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y)
local notation "Yw" => wrapInner I L p k (r+1) b epsilon Y

theorem local_step (j : Fin (r+1)) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k
      (arrowGraph r b epsilon (CycleFactorReversalR9.previous r j)) 1
      (targetInner r I L Y Yw j)=ambientStep L r G S W j := by
  cases j using Fin.cases with
  | zero =>
    simpa only [previous_zero,arrowGraph,Fin.lastCases_last,targetInner,
      Fin.cases_zero,ambientStep] using
      TypeAPrimeGraphWrapSchemeR10.wrap_morphism L I p k (r+1) b epsilon Y
  | succ j =>
    simp only [previous_succ,arrowGraph,Fin.lastCases_castSucc,targetInner,
      Fin.cases_succ,ambientStep]

theorem scheme_eq :
    TypeAProductCorrectedFixedR10.schemeWord L (Fin (r+1)) I p
      (TypeAProjectiveDualWordR9.successor r).symm (fun _=>k)
      (fun j=>arrowGraph r b epsilon (CycleFactorReversalR9.previous r j))
      (fun _=>1) (targetInner r I L Y Yw)=
    ConstantSkewSpecialLinearLangR8.skewWord L I p k b 1 Y r S := by
  have hp : ((TypeAProjectiveDualWordR9.successor r).symm : Fin (r+1) → Fin (r+1))=predecessor r := by
    funext j
    cases j using Fin.cases <;> simp [TypeAProjectiveDualWordR9.successor,predecessor]
  unfold TypeAProductCorrectedFixedR10.schemeWord
  simp only [local_step]
  rw [hp,groupMap_eq_skew]
  rfl

end Feit.TypeAOrderedSkewSchemeR10
