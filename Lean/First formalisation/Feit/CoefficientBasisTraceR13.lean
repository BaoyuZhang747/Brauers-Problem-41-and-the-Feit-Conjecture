import Feit.SemilinearBasisMatrixReturnR13
import Feit.BrauerRealisation

/-! The same fixed coordinates used for upper return matrices preserve the
actual operator traces. No character identification is assumed. -/
noncomputable section
namespace Feit.CoefficientBasisTraceR13
open SemilinearBasisMatrixReturnR13

variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem matrix_trace (e : V ≃ₗ[K] (I → K)) (f : Module.End K V) :
    Matrix.trace (matrixAlgEquiv e f) = LinearMap.trace K V f := by
  change Matrix.trace (LinearMap.toMatrix' (e.conj f)) = _
  exact (LinearMap.trace_eq_matrix_trace K (Pi.basisFun K I) (e.conj f)).symm.trans
    (LinearMap.trace_conj' f e)

theorem unit_trace (e : V ≃ₗ[K] (I → K)) (f : (Module.End K V)ˣ) :
    Matrix.trace (matrixUnit e f : Matrix I I K) =
      LinearMap.trace K V (f : Module.End K V) :=
  matrix_trace e (f : Module.End K V)

end Feit.CoefficientBasisTraceR13
