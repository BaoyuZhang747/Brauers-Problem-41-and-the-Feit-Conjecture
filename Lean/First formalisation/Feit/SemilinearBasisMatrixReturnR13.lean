import Feit.CoefficientSemilinearReturn
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! A genuine semilinear equivalence gives an invertible return matrix in any
fixed finite coordinates. The same scalar in the original operator equation
is retained, including for a whole family of operators. -/
noncomputable section
namespace Feit.SemilinearBasisMatrixReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module K V]

def matrixAlgEquiv (e : V ≃ₗ[K] (I → K)) :
    Module.End K V ≃ₐ[K] Matrix I I K :=
  (e.conjAlgEquiv K).trans LinearMap.toMatrixAlgEquiv'

def matrixUnit (e : V ≃ₗ[K] (I → K)) :
    (Module.End K V)ˣ →* (Matrix I I K)ˣ :=
  Units.map (matrixAlgEquiv e).toMonoidHom

theorem matrixAlgEquiv_apply (e : V ≃ₗ[K] (I → K)) (A : Module.End K V) (x : V) :
    (matrixAlgEquiv e A).mulVec (e x) = e (A x) := by
  change (LinearMap.toMatrix' ((e.conjAlgEquiv K) A)).mulVec (e x) = _
  rw [LinearMap.toMatrix'_mulVec]
  change e (A (e.symm (e x))) = _
  rw [e.symm_apply_apply]

def linearPart (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V) : (I → K) ≃ₗ[K] (I → K) :=
  (coordinateSemilinear γ).symm.trans ((e.symm.trans T).trans e)

def returnMatrix (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V) : (Matrix I I K)ˣ :=
  Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (linearPart e γ T))

theorem returnMatrix_apply (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V) (x : V) :
    (returnMatrix e γ T : Matrix I I K).mulVec (γ ∘ e x) = e (T x) := by
  change (LinearMap.toMatrix' (linearPart e γ T).toLinearMap).mulVec (γ ∘ e x) = _
  rw [LinearMap.toMatrix'_mulVec]
  change e (T (e.symm ((coordinateSemilinear γ).symm
    (coordinateSemilinear γ (e x))))) = _
  rw [LinearEquiv.symm_apply_apply, e.symm_apply_apply]

theorem returnMatrix_eq (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V) (A : Module.End K V) (c : K)
    (hT : ∀ x, T (A x) = c • A (T x)) :
    (returnMatrix e γ T : Matrix I I K) * (matrixAlgEquiv e A).map γ =
      c • (matrixAlgEquiv e A * (returnMatrix e γ T : Matrix I I K)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  obtain ⟨x, rfl⟩ := (e.trans (coordinateSemilinear γ)).surjective y
  change (_ : Matrix I I K).mulVec (γ ∘ e x) = (_ : Matrix I I K).mulVec (γ ∘ e x)
  have hγ : ((matrixAlgEquiv e A).map γ).mulVec (γ ∘ e x) = γ ∘ e (A x) := by
    funext i
    exact (RingHom.map_mulVec γ.toRingHom (matrixAlgEquiv e A) (e x) i).symm.trans
      (congrArg γ (congrFun (matrixAlgEquiv_apply e A x) i))
  rw [← Matrix.mulVec_mulVec, hγ, returnMatrix_apply, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, returnMatrix_apply, matrixAlgEquiv_apply, hT, e.map_smul]

theorem family_return {H : Type*} (e : V ≃ₗ[K] (I → K)) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (q : H → (Module.End K V)ˣ) (c : H → K)
    (hT : ∀ h x, T ((q h : Module.End K V) x) = c h • (q h : Module.End K V) (T x))
    (h : H) :
    (returnMatrix e γ T : Matrix I I K) * (matrixUnit e (q h) : Matrix I I K).map γ =
      c h • ((matrixUnit e (q h) : Matrix I I K) * (returnMatrix e γ T : Matrix I I K)) :=
  returnMatrix_eq e γ T (q h : Module.End K V) (c h) (hT h)

theorem exists_basis_return {H : Type*} (b : Module.Basis I K V) (γ : K ≃+* K)
    (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)
    (q : H → (Module.End K V)ˣ) (c : H → K)
    (hT : ∀ h x, T ((q h : Module.End K V) x) = c h • (q h : Module.End K V) (T x)) :
    ∃ S : (Matrix I I K)ˣ, ∀ h,
      (S : Matrix I I K) * (matrixUnit b.equivFun (q h) : Matrix I I K).map γ =
        c h • ((matrixUnit b.equivFun (q h) : Matrix I I K) * (S : Matrix I I K)) :=
  ⟨returnMatrix b.equivFun γ T, family_return b.equivFun γ T q c hT⟩

end Feit.SemilinearBasisMatrixReturnR13
