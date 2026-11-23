import Feit.GradedMatrixDatumFrobeniusR3

/-! The actual graph and form-twisted Frobenius actions on graded matrix
data. The projector index is reversed and the operator is negated under
transpose, exactly as for the source cocharacter and nilpotent covector. -/

namespace Feit.GradedMatrixDatumGraphR3
open GradedMatrixDatumActionR3

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def graph : Datum K n ≃ Datum K n where
  toFun d := ⟨fun a => (d.projectors (-a)).transpose, -d.operator.transpose⟩
  invFun d := ⟨fun a => (d.projectors (-a)).transpose, -d.operator.transpose⟩
  left_inv d := by
    apply Datum.ext
    · funext a; simp
    · simp
  right_inv d := by
    apply Datum.ext
    · funext a; simp
    · simp

omit [Fintype n] [DecidableEq n] in
@[simp] theorem graph_projectors (d : Datum K n) (a : ℤ) :
    (graph d).projectors a = (d.projectors (-a)).transpose := rfl

omit [Fintype n] [DecidableEq n] in
@[simp] theorem graph_operator (d : Datum K n) :
    (graph d).operator = -d.operator.transpose := rfl

theorem graph_smul (u : (Matrix n n K)ˣ) (d : Datum K n) :
    graph (u • d) = MatrixGraphFrobeniusR3.inverseTranspose u • graph d := by
  apply Datum.ext
  · funext a
    change (u.val * d.projectors (-a) * u.inv).transpose =
      u.inv.transpose * (d.projectors (-a)).transpose * u.val.transpose
    simp only [Matrix.transpose_mul, mul_assoc]
  · change -(u.val * d.operator * u.inv).transpose =
      u.inv.transpose * (-d.operator.transpose) * u.val.transpose
    simp only [Matrix.transpose_mul, mul_neg, neg_mul, mul_assoc]

def conjugation (u : (Matrix n n K)ˣ) : Datum K n ≃ Datum K n where
  toFun d := u • d
  invFun d := u⁻¹ • d
  left_inv d := inv_smul_smul u d
  right_inv d := smul_inv_smul u d

@[simp] theorem conjugation_apply (u : (Matrix n n K)ˣ) (d : Datum K n) :
    conjugation u d = u • d := rfl

/-- The datum action paired with the actual form-twisted matrix-group
automorphism; no finite-order condition on the coefficient map is imposed. -/
def twisted (σ : K ≃+* K) (H : (Matrix n n K)ˣ) : Datum K n ≃ Datum K n :=
  ((GradedMatrixDatumFrobeniusR3.coefficients σ).trans graph).trans (conjugation H⁻¹)

theorem twisted_projectors (σ : K ≃+* K) (H : (Matrix n n K)ˣ)
    (d : Datum K n) (a : ℤ) :
    (twisted σ H d).projectors a =
      H.inv * ((d.projectors (-a)).map σ).transpose * H.val := rfl

theorem twisted_operator (σ : K ≃+* K) (H : (Matrix n n K)ˣ) (d : Datum K n) :
    (twisted σ H d).operator = H.inv * (-(d.operator.map σ).transpose) * H.val := rfl

theorem twisted_smul (σ : K ≃+* K) (H u : (Matrix n n K)ˣ) (d : Datum K n) :
    twisted σ H (u • d) = MatrixGraphFrobeniusR3.twisted σ H u • twisted σ H d := by
  change H⁻¹ • graph (GradedMatrixDatumFrobeniusR3.coefficients σ (u • d)) =
    MatrixGraphFrobeniusR3.twisted σ H u •
      (H⁻¹ • graph (GradedMatrixDatumFrobeniusR3.coefficients σ d))
  rw [GradedMatrixDatumFrobeniusR3.coefficients_smul, graph_smul,
    MatrixGraphFrobeniusR3.twisted_apply]
  simp only [smul_smul]
  congr 1
  group

end Feit.GradedMatrixDatumGraphR3
