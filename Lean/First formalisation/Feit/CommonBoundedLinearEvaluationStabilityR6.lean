import Feit.CommonBoundedLinearIndexRestrictionR6
import Feit.MultialphabetHLAlphabetRestrictionR6

/-! Exact common-bound GL evaluation comparison. The polynomial map deletes
scalar orbits of period above r and surplus variables above r. Compatibility
of an actual numerator with this literal map remains an explicit equation
to prove, rather than a character-value or coordinate assumption. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe u w
namespace Feit.CommonBoundedLinearEvaluationStabilityR6
open MvPolynomial FiniteScalarFrobeniusOrbitsR3 CommonBoundedLinearPrimaryR6
open CommonBoundedLinearIndexRestrictionR6 MultialphabetSymmetricCoordinatesR3
open MultialphabetNormalizedBaseChangeR3 MultialphabetIndexRestrictionR6

variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (N r : ℕ) (hr : r ≤ N)

def truncatePolynomial :
    MvPolynomial (LinearOrbits F L N × Fin N) ℂ →+*
      MvPolynomial (LinearOrbits F L r × Fin r) ℂ :=
  (MultialphabetHLVariableStabilityR6.truncate ℂ r N).comp
    (MultialphabetHLAlphabetRestrictionR6.restrict ℂ (inclusion F L N r hr) N)

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u,u})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
theorem evaluate_truncate
    (P : space ℂ (linearDegree F L (n := N)) N r)
    (Q : space ℂ (linearDegree F L (n := r)) r r)
    (hPQ : truncatePolynomial F L N r hr P.val = Q.val)
    (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    evaluate F L hJordan N r hr h hb P g = evaluate F L hJordan r r le_rfl h hb Q g := by
  let j := inclusion F L N r hr
  let e := restrictIndex (linearDegree F L (n := N)) N r j j.injective
    (omitted_weight F L N r hr)
  let Bn := normalizedBasis h hb (algebraMap ℚ ℂ) (linearDegree F L (n := N)) N r
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
  let Bm := normalizedBasis h hb (algebraMap ℚ ℂ) (linearDegree F L (n := N) ∘ j) N r
    (fun o => (linearDegree_bounds F L (j o)).1) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
  let q : space ℂ (linearDegree F L (n := N) ∘ j) N r := ∑ i, (Bn.repr P i) • Bm (e i)
  have hq : MultialphabetHLAlphabetRestrictionR6.restrict ℂ j N P.val = q.val := by
    have he := congrArg
      (fun v : space ℂ (linearDegree F L (n := N)) N r =>
        MultialphabetHLAlphabetRestrictionR6.restrict ℂ j N v.val) (Bn.sum_repr P)
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
      map_sum, map_mul, MultialphabetHLAlphabetRestrictionR6.restrict_C] at he
    simp only [Bn, MultialphabetHLAlphabetRestrictionR6.restrict_normalizedBasis
      j j.injective N h hb hs (linearDegree F L (n := N)) r
      (fun o => (linearDegree_bounds F L o).1) (omitted_weight F L N r hr)
      (algebraMap ℚ ℂ) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)] at he
    simpa only [q, Bn, Bm, e, Submodule.coe_sum, Submodule.coe_smul,
      MvPolynomial.smul_eq_C_mul] using he.symm
  have hqQ : MultialphabetHLVariableStabilityR6.truncate ℂ r N q.val = Q.val := by
    rw [← hq]
    exact hPQ
  have hfirst := MultialphabetHLAlphabetRestrictionR6.coefficients_restrict
    j j.injective N h hb hs (linearDegree F L (n := N)) r
    (fun o => (linearDegree_bounds F L o).1) (omitted_weight F L N r hr)
    (algebraMap ℚ ℂ) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
    P q hq (index F L hJordan N r hr g)
  have hsecond := MultialphabetHLVariableStabilityR6.coefficients_truncate h hb hs
    (linearDegree F L (n := r)) r N r le_rfl hr (fun o => (linearDegree_bounds F L o).1)
    (algebraMap ℚ ℂ) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
    q Q hqQ (e (index F L hJordan N r hr g))
  have he := hfirst.trans hsecond
  rw [index_restriction F L N r hr hJordan g] at he
  exact he

end Feit.CommonBoundedLinearEvaluationStabilityR6
