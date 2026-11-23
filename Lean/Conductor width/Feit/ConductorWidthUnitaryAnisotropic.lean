import Feit.ConductorWidthUnitaryReflection

/-! Transitivity of the original GU3 on each nonzero Hermitian norm
fiber. At most one explicit rank-one unitary map and scalar negation
are needed. The characteristic and nonzero-norm assumptions are stated. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def normOneNegation : normOne q :=
  ⟨-1, (CenteredUnitaryScalarCentralizerR3.mem_normOneUnits
    (ZMod q) (QuadraticField q) (quadratic_degree q) (-1)).mpr (by
      simp [-sigma_apply])⟩

theorem exists_nonzero_norm_transporter (hq : Admissible q) (v w : NaturalSpace q)
    (hn : standardPair q v v = standardPair q w w)
    (hv : standardPair q v v ≠ 0) :
    ∃ g : GU3 q, operator q g v = w := by
  by_cases hc : standardPair q (v - w) v = 0
  · have hcv : standardPair q w v = standardPair q v v := by
      rw [standardPair_sub_left] at hc
      exact (sub_eq_zero.mp hc).symm
    have he : standardPair q (v - -w) v = 2 * standardPair q v v := by
      rw [standardPair_sub_left]
      have hm : standardPair q (-w) v = -standardPair q w v := by
        simp only [standardPair, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
      rw [hm, hcv]
      ring
    have hc' : standardPair q (v - -w) v ≠ 0 := by
      rw [he]
      exact mul_ne_zero (two_ne_zero q hq) hv
    have hn' : standardPair q v v = standardPair q (-w) (-w) := by
      rw [standardPair_neg]
      exact hn
    let g := reflectionElement q (v - -w) (standardPair q (v - -w) v) hc'
      (standardPair_difference q v (-w) hn')
    have hg : operator q g v = -w := reflectionElement_moves q v (-w) hn' hc'
    refine ⟨scalar q (normOneNegation q) * g, ?_⟩
    rw [map_mul]
    change operator q (scalar q (normOneNegation q)) (operator q g v) = w
    rw [hg, operator_scalar]
    change (-1 : QuadraticField q) • (-w) = w
    simp
  · exact ⟨reflectionElement q (v - w) (standardPair q (v - w) v) hc
      (standardPair_difference q v w hn), reflectionElement_moves q v w hn hc⟩

end Feit.ConductorWidthUnitaryHeisenberg
