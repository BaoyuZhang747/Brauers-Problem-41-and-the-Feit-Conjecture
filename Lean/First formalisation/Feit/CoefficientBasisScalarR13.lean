import Feit.SemilinearBasisMatrixReturnR13
import Feit.ModularCyclicExtensionScalar
import Feit.ProjectiveMatrixDualityR2

/-! The actual fixed-coordinate units preserve scalar operators and express
the same semilinear return as the unit equation used by the cocycle cover. -/
noncomputable section
namespace Feit.CoefficientBasisScalarR13
open SemilinearBasisMatrixReturnR13 ProjectiveMatrixDuality

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module K V]

theorem matrixUnit_scalar (e : V ≃ₗ[K] (I → K)) (z : Kˣ) :
    matrixUnit e (ModularCyclicExtension.scalarUnit z) = scalar z := by
  apply Units.ext
  change matrixAlgEquiv e ((z : K) • (1 : Module.End K V)) = (scalar (ι := I) z : Matrix I I K)
  rw [scalar_coe, map_smul, map_one]

theorem unit_return (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (q : (Module.End K V)ˣ) (z : Kˣ)
    (hT : ∀ x, T ((q : Module.End K V) x) = (z : K) • (q : Module.End K V) (T x)) :
    returnMatrix e γ T * coefficient γ (matrixUnit e q) =
      scalar z * matrixUnit e q * returnMatrix e γ T := by
  apply Units.ext
  simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul]
    using family_return e γ T (fun _ : Unit => q) (fun _ => (z : K))
      (fun _ => hT) ()

end Feit.CoefficientBasisScalarR13
