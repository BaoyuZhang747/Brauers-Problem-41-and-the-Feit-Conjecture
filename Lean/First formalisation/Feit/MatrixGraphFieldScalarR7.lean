import Feit.StandardUnitaryMatrixActionsR7
import Feit.WeightCentralizerFixedDeterminantR7
import Feit.MatrixFrobeniusScalarTorusR6

/-! Literal scalar and determinant covariance of arbitrary matrix graph-field
words, including an actual inner correction. No covariance premise is used. -/
noncomputable section
namespace Feit.MatrixGraphFieldScalarR7
open Matrix MatrixGraphFrobeniusR3 StandardUnitaryMatrixActionsR7
open StandardMatrixFixedDeterminantR6 MatrixFrobeniusScalarTorusR6
open WeightCentralizerFixedDeterminantR7
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem action_scalar (sigma : L≃+*L) (b : Bool) (c : Lˣ) :
    matrixAction L sigma b (GeneralLinearGroup.scalar I c)=
      GeneralLinearGroup.scalar I (scalarAction L b sigma c) := by
  cases b
  · exact coefficients_scalar I L sigma c
  · change inverseTranspose (coefficients sigma (GeneralLinearGroup.scalar I c))=_
    rw [coefficients_scalar,graph_scalar]
    rfl

theorem action_det (sigma : L≃+*L) (b : Bool) (g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det (matrixAction L sigma b g)=
      scalarAction L b sigma (GeneralLinearGroup.det g) := by
  cases b
  · exact coefficients_det L I sigma g
  · change GeneralLinearGroup.det (inverseTranspose (coefficients sigma g))=_
    exact inverseCoefficients_det L I sigma g

theorem corrected_scalar (sigma : L≃+*L) (b : Bool) (t : GeneralLinearGroup I L) (c : Lˣ) :
    (MulAut.conj t*matrixAction L (I:=I) sigma b) (GeneralLinearGroup.scalar I c)=
      GeneralLinearGroup.scalar I (scalarAction L b sigma c) := by
  change MulAut.conj t (matrixAction L sigma b (GeneralLinearGroup.scalar I c))=_
  rw [action_scalar,conjugation_scalar]

theorem corrected_det (sigma : L≃+*L) (b : Bool) (t g : GeneralLinearGroup I L) :
    GeneralLinearGroup.det ((MulAut.conj t*matrixAction L (I:=I) sigma b) g)=
      scalarAction L b sigma (GeneralLinearGroup.det g) := by
  change GeneralLinearGroup.det (t*matrixAction L sigma b g*t⁻¹)=_
  rw [map_mul,map_mul,map_inv,action_det]
  simp only [mul_comm (GeneralLinearGroup.det t),mul_assoc,inv_mul_cancel,mul_one]

end Feit.MatrixGraphFieldScalarR7
