import Feit.CommonBoundedLinearZeroR6
import Feit.GreenAllRankCharactersR6

/-! At its own rank the common-bound evaluator is the original full Green
matrix formula. The all-rank canonical character comparison uses the old
positive-rank formula input and proves the rank-zero polynomial unit. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedLinearCanonicalR6
open CommonBoundedLinearPrimaryR6 CommonBoundedLinearZeroR6
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3 FiniteDualSchurPolynomialsR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

private theorem formula_cast {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : Fintype.card I = n) (lam : LinearLabels F L n)
    (g : (Matrix I I F)ˣ)
    (hsum : (∑ o : LinearOrbits F L n, linearDegree F L o *
      (FiniteMatrixPrimaryOrbitsR3.linearOrbitPartition F L hJordan g o.val).card) = n) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
      (cast (congrArg (LinearLabels F L) hn.symm) lam) g =
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb (algebraMap ℚ ℂ)
      (linearDegree F L (n := n)) n n (fun o => (linearDegree_bounds F L o).1)
      (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)).repr (linearVector F L n lam)
      (boundedIndex (linearDegree F L (n := n)) n n le_rfl
        (fun o => FiniteMatrixPrimaryOrbitsR3.linearOrbitPartition F L hJordan g o.val)
        (fun o => (linearDegree_bounds F L o).1) hsum) := by
  subst n
  rfl

theorem evaluate_original_formula (n : ℕ) (lam : LinearLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    evaluate F L hJordan n n le_rfl h hb (linearVector F L n lam) g =
      FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g := by
  exact (formula_cast h hb hJordan F L n (Fintype.card_fin n) lam g
    (data_total F L hJordan n n le_rfl g)).symm

theorem linearVector_zero (lam : LinearLabels F L 0) :
    linearVector F L 0 lam = oneVector (linearDegree F L (n := 0)) 0 := by
  haveI : IsEmpty (LinearDualOrbits F L 0) := ⟨fun o => by
    have hd := degree_bounds (FiniteMatrixPrimaryOrbitsR3.scalarFrobenius F L)
      (commonLevel 0) ℂ 0 o
    omega⟩
  apply Subtype.ext
  simp [linearVector, FiniteDualSchurPolynomialsR3.linearExpression, oneVector_val]

variable (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

include hs in
theorem evaluate_original_allRank (n : ℕ) (lam : LinearLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    evaluate F L hJordan n n le_rfl h hb (linearVector F L n lam) g =
      GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L n lam g := by
  by_cases hn : 0 < n
  · rw [GreenAllRankCharactersR6.linearFull_pos h hb hJordan hGL F L n hn,
      FullGreenFormulaCharactersR4.linearCharacter_apply]
    exact evaluate_original_formula h hb hJordan F L n lam g
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rw [GreenAllRankCharactersR6.linearFull_zero_apply, linearVector_zero F L]
    exact evaluate_one h hb hs F L hJordan 0 g

end Feit.CommonBoundedLinearCanonicalR6
