import Feit.WeightedUnipotentTraceCharacterR2
import Feit.TraceAdditiveCharacterTransportR2
import Feit.MatrixGraphFrobeniusR3

/-! Inverse transpose is negative transpose only to first order in the
weighted filtration. The actual quadratic error is proved to lie in twice
the filtration degree; the degree-minus-two trace kills it on U2. -/

noncomputable section
namespace Feit.WeightedGraphTraceTransportR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2 WeightedTraceFunctionalR2
open MatrixWeightTracePairingR2 TraceAdditiveCharacterTransportR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The literal error in replacing the inverse deviation by its negative. -/
theorem inverse_deviation_error (u : (Matrix n n K)ˣ) :
    (u.inv - 1) + (u.val - 1) = -((u.val - 1) * (u.inv - 1)) := by
  have h := u.val_inv
  noncomm_ring [h]

theorem inverse_deviation_error_mem (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : (Matrix n n K)ˣ) (hu : u ∈ unitSubgroup K w a ha) :
    (u.inv - 1) + (u.val - 1) ∈ filtration K w (a + a) := by
  rw [inverse_deviation_error]
  exact Submodule.neg_mem _ (mul_mem_filtration w a a _ _ hu
    (inverse_sub_one_mem w a ha u hu))

theorem trace_inverse_deviation_error (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : (Matrix n n K)ˣ)
    (hu : u ∈ unitSubgroup K w 2 (by decide)) :
    Matrix.trace (D * ((u.inv - 1) + (u.val - 1))) = 0 :=
  traceAgainst_eq_zero_of_filtration w (-2) 4 (by decide) D _ hD
    (inverse_deviation_error_mem w 2 (by decide) u hu)

/-- The actual group graph map followed by the specified conjugation. -/
def graphConjugation (g : (Matrix n n K)ˣ) : (Matrix n n K)ˣ ≃* (Matrix n n K)ˣ :=
  MatrixGraphFrobeniusR3.inverseTranspose.trans (MulAut.conj g)

theorem graphConjugation_apply (g u : (Matrix n n K)ˣ) :
    graphConjugation g u = g * MatrixGraphFrobeniusR3.inverseTranspose u * g⁻¹ := by
  simp [graphConjugation]

theorem graphConjugation_deviation (g u : (Matrix n n K)ˣ) :
    (graphConjugation g u).val - 1 = g.val * (u.inv - 1).transpose * g.inv := by
  rw [graphConjugation_apply]
  change g.val * u.inv.transpose * g.inv - 1 = _
  simp only [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, sub_mul, mul_one,
    g.val_inv]

/-- Exact transformed error, before taking its vanishing trace. -/
theorem graphConjugation_leading_error (g u : (Matrix n n K)ˣ) :
    ((graphConjugation g u).val - 1) - g.val * (-(u.val - 1).transpose) * g.inv =
      g.val * ((u.inv - 1) + (u.val - 1)).transpose * g.inv := by
  rw [graphConjugation_deviation]
  simp only [Matrix.transpose_add, mul_add, add_mul, mul_neg, neg_mul, sub_neg_eq_add]

theorem trace_graph_linear (g : (Matrix n n K)ˣ) (D X : Matrix n n K)
    (hg : g.val * (-D.transpose) * g.inv = D) :
    Matrix.trace (D * (g.val * (-X.transpose) * g.inv)) = Matrix.trace (D * X) := by
  have h := (matrixPairing_conjugate K g (-D.transpose) (-X.transpose)).trans
    (matrixPairing_graph K D X)
  change Matrix.trace ((g.val * (-D.transpose) * g.inv) *
    (g.val * (-X.transpose) * g.inv)) = _ at h
  rwa [hg] at h

/-- The higher-degree error is annihilated by the literal original trace. -/
theorem trace_graphConjugation_error (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (g : (Matrix n n K)ˣ)
    (hg : g.val * (-D.transpose) * g.inv = D) (u : (Matrix n n K)ˣ)
    (hu : u ∈ unitSubgroup K w 2 (by decide)) :
    Matrix.trace (D * (((graphConjugation g u).val - 1) -
      g.val * (-(u.val - 1).transpose) * g.inv)) = 0 := by
  rw [graphConjugation_leading_error]
  have h := trace_graph_linear g D (-((u.inv - 1) + (u.val - 1))) hg
  simp only [Matrix.transpose_neg, neg_neg, mul_neg, Matrix.trace_neg] at h
  rw [h, trace_inverse_deviation_error w D hD u hu, neg_zero]

/-- Literal trace invariance is derived, not a supplied covariance premise. -/
theorem trace_graphConjugation (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (g : (Matrix n n K)ˣ)
    (hg : g.val * (-D.transpose) * g.inv = D) (u : (Matrix n n K)ˣ)
    (hu : u ∈ unitSubgroup K w 2 (by decide)) :
    Matrix.trace (D * ((graphConjugation g u).val - 1)) =
      Matrix.trace (D * (u.val - 1)) := by
  have h := trace_graphConjugation_error w D hD g hg u hu
  rw [mul_sub, Matrix.trace_sub, sub_eq_zero] at h
  exact h.trans (trace_graph_linear g D (u.val - 1) hg)

end Feit.WeightedGraphTraceTransportR3
