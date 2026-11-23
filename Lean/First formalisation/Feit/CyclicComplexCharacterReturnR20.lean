import Feit.CyclicComplexSemilinearReturnR20
import Feit.CoefficientBasisTraceR13
import Feit.MatrixReturns

/-! Character return on the SAME complex constituent carrier.
The existing semilinear matrix-return and matrix-trace theorems are joined
through the existing fixed-coordinate trace identity. No character or
coefficient response is selected again. -/

noncomputable section
namespace Feit.CyclicComplexCharacterReturnR20
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Operator
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Public operator form of the existing coefficient-matrix trace return. -/
theorem trace_return (gamma : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom gamma] V)
    (A : Module.End K V) (c : K) (hT : ∀ x, T (A x) = c • A (T x)) :
    gamma (LinearMap.trace K V A) = c * LinearMap.trace K V A := by
  let e := (Module.finBasis K V).equivFun
  let M := SemilinearBasisMatrixReturnR13.returnMatrix e gamma T
  let N := SemilinearBasisMatrixReturnR13.matrixAlgEquiv e A
  have hm := SemilinearBasisMatrixReturnR13.returnMatrix_eq e gamma T A c hT
  have ht := Feit.coefficient_trace_return gamma M c N
    (by simpa only [smul_mul_assoc] using hm)
  simpa only [N, CoefficientBasisTraceR13.matrix_trace] using ht

theorem character_return {H : Type*} [Monoid H]
    (R : Representation K H V) (gamma : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom gamma] V) (chi : H → K)
    (hreturn : ∀ a x, T (R a x) = chi a • R a (T x)) (a : H) :
    gamma (R.character a) = chi a * R.character a :=
  trace_return gamma T (R a) (chi a) (hreturn a)
end Operator

open CyclicAutomorphismAmbient CyclicComplexSemilinearReturnR20

/-- The original return scalar gives the character identity after the SAME transport. -/
theorem extension_character_return
    {K G V W : Type*} [Field K] [Algebra K ℂ] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    (phi : MulAut G) (R : Representation K (Ambient phi) V)
    (tau : Representation K G V) (eta : Representation ℂ G W)
    (e : Representation.Equiv eta (IntegralReduction.baseChange (k := ℂ) tau))
    (gamma : K ≃+* K) (sigma : ℂ ≃+* ℂ)
    (hcompat : ∀ c : K, sigma (algebraMap K ℂ c) = algebraMap K ℂ (gamma c))
    (S : V ≃ₛₗ[RingHomClass.toRingHom gamma] V) (chi : Ambient phi → K)
    (hreturn : ∀ a x, S (R a x) = chi a • R a (S x)) (a : Ambient phi) :
    sigma ((CyclicComplexConstituentExtensionR20.extension phi R tau eta e).character a) =
      algebraMap K ℂ (chi a) *
        (CyclicComplexConstituentExtensionR20.extension phi R tau eta e).character a :=
  character_return (CyclicComplexConstituentExtensionR20.extension phi R tau eta e) sigma
    (conjugateTensor e.toLinearEquiv gamma sigma hcompat S)
    (fun b => algebraMap K ℂ (chi b))
    (extension_return phi R tau eta e gamma sigma hcompat S chi hreturn) a

end Feit.CyclicComplexCharacterReturnR20
