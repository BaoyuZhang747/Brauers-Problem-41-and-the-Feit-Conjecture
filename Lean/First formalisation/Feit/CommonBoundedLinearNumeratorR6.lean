import Feit.CommonBoundedLinearDualPowersR6
import Feit.CommonBoundedLinearCanonicalR6
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Original canonical GL numerators in one common larger scalar alphabet.
The original genuine dual label, usual transpose, minimal characters and
degree cutoff are unchanged. Literal truncation returns the original
numerator, so the normalized evaluation is the same actual all-rank Irr. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedLinearNumeratorR6
open MvPolynomial FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusDualLabelsR3 FiniteNewtonDeterminantR3
open CommonBoundedLinearEvaluationStabilityR6 CommonBoundedLinearDualPowersR6
open MultialphabetSymmetricCoordinatesR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (N r : ℕ) (hr : r ≤ N)

def schur (o : LinearDualOrbits F L r) (μ : YoungDiagram) :
    MvPolynomial (LinearOrbits F L N × Fin N) ℂ :=
  diagramExpression (power F L N r hr o) μ

theorem schur_weighted (o : LinearDualOrbits F L r) (μ : YoungDiagram) :
    (schur F L N r hr o μ).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (linearDegree F L (n := N)) N)
      (degree F L r o * μ.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted _ _ _
    (power_weighted F L N r hr o) μ

theorem schur_rename (o : LinearDualOrbits F L r) (μ : YoungDiagram)
    (s : ∀ _ : LinearOrbits F L N, Equiv.Perm (Fin N)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation N s) (schur F L N r hr o μ) =
      schur F L N r hr o μ := by
  change ((rename (FiniteGreenAlphabetR3.alphabetPermutation N s)).restrictScalars ℚ)
    (diagramExpression (power F L N r hr o) μ) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact power_rename F L N r hr o j s

theorem schur_truncate (o : LinearDualOrbits F L r) (μ : YoungDiagram) :
    truncatePolynomial F L N r hr (schur F L N r hr o μ) =
      FiniteDualSchurPolynomialsR3.linearSchur F L r o μ := by
  change (truncatePolynomial F L N r hr).toRatAlgHom
    (diagramExpression (power F L N r hr o) μ) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact power_truncate F L N r hr o j

def expression (lam : LinearLabels F L r) : MvPolynomial (LinearOrbits F L N × Fin N) ℂ :=
  ∏ o, schur F L N r hr o (lam.val o).transpose

theorem expression_weighted (lam : LinearLabels F L r) :
    (expression F L N r hr lam).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (linearDegree F L (n := N)) N) r := by
  have he := IsWeightedHomogeneous.prod Finset.univ
    (fun o => schur F L N r hr o (lam.val o).transpose)
    (fun o => degree F L r o * (lam.val o).transpose.card)
    (fun o _ => schur_weighted F L N r hr o (lam.val o).transpose)
  simpa only [expression, CommonBoundedLinearDualPowersR6.degree, PartitionShapeEquivalenceR3.card_transpose, lam.property] using he

theorem expression_rename (lam : LinearLabels F L r)
    (s : ∀ _ : LinearOrbits F L N, Equiv.Perm (Fin N)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation N s) (expression F L N r hr lam) =
      expression F L N r hr lam := by
  unfold expression
  rw [map_prod]
  exact Finset.prod_congr rfl (fun o _ => schur_rename F L N r hr o _ s)

def vector (lam : LinearLabels F L r) : space ℂ (linearDegree F L (n := N)) N r :=
  ⟨expression F L N r hr lam, expression_weighted F L N r hr lam,
    fun s => expression_rename F L N r hr lam s⟩

theorem vector_truncate (lam : LinearLabels F L r) :
    truncatePolynomial F L N r hr (vector F L N r hr lam).val =
      (FiniteDualSchurPolynomialsR3.linearVector F L r lam).val := by
  change truncatePolynomial F L N r hr (∏ o, schur F L N r hr o (lam.val o).transpose) = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun o _ => schur_truncate F L N r hr o _)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

include hs in
theorem evaluate_canonical (lam : LinearLabels F L r) (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    CommonBoundedLinearPrimaryR6.evaluate F L hJordan N r hr h hb (vector F L N r hr lam) g =
      GreenAllRankCharactersR6.linearFull h hb hJordan hGL F L r lam g :=
  (evaluate_truncate F L N r hr hJordan h hb hs _ _ (vector_truncate F L N r hr lam) g).trans
    (CommonBoundedLinearCanonicalR6.evaluate_original_allRank h hb hJordan F L hs hGL r lam g)

end Feit.CommonBoundedLinearNumeratorR6
