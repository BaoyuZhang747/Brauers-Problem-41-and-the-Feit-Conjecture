import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Base change of an actual basis of a finite function module along an
arbitrary ring homomorphism. The two original inverse coordinate matrices
remain inverse after entrywise application of the homomorphism. No
injectivity, flatness, field, or basis-preservation premise is used. -/

noncomputable section
namespace Feit.FiniteFunctionBasisBaseChangeR3
open Module
open Matrix

variable {R S ι O : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [Fintype O]

local instance : DecidableEq ι := Classical.decEq _
local instance : DecidableEq O := Classical.decEq _

variable (f : R →+* S) (e : (O → R) ≃ₗ[R] (ι → R))

theorem inverse_matrices_left :
    LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap =
      (1 : Matrix O O R) := by
  rw [← LinearMap.toMatrix'_comp]
  have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  rw [h, LinearMap.toMatrix'_id]

theorem inverse_matrices_right :
    LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap =
      (1 : Matrix ι ι R) := by
  rw [← LinearMap.toMatrix'_comp]
  have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  rw [h, LinearMap.toMatrix'_id]

theorem mapped_inverse_left :
    (LinearMap.toMatrix' e.symm.toLinearMap).map f *
      (LinearMap.toMatrix' e.toLinearMap).map f = (1 : Matrix O O S) := by
  have h := congrArg (fun M : Matrix O O R => M.map f) (inverse_matrices_left e)
  simpa using h

theorem mapped_inverse_right :
    (LinearMap.toMatrix' e.toLinearMap).map f *
      (LinearMap.toMatrix' e.symm.toLinearMap).map f = (1 : Matrix ι ι S) := by
  have h := congrArg (fun M : Matrix ι ι R => M.map f) (inverse_matrices_right e)
  simpa using h

/-- The actual coordinate equivalence after coefficient base change. -/
def coordinateEquiv : (O → S) ≃ₗ[S] (ι → S) :=
  Matrix.toLin'OfInv (mapped_inverse_left f e) (mapped_inverse_right f e)

@[simp] theorem coordinateEquiv_apply (v : O → S) :
    coordinateEquiv f e v = (LinearMap.toMatrix' e.toLinearMap).map f *ᵥ v := rfl

@[simp] theorem coordinateEquiv_symm_apply (v : ι → S) :
    (coordinateEquiv f e).symm v = (LinearMap.toMatrix' e.symm.toLinearMap).map f *ᵥ v := rfl

/-- A genuine basis over the target ring, with the same finite index set. -/
def basis (b : Basis ι R (O → R)) : Basis ι S (O → S) :=
  Basis.ofEquivFun (coordinateEquiv f b.equivFun)

@[simp] theorem basis_apply (b : Basis ι R (O → R)) (i : ι) (o : O) :
    basis f b i o = f (b i o) := by
  rw [basis, Basis.coe_ofEquivFun]
  change (coordinateEquiv f b.equivFun).symm (Pi.single i 1) o = _
  rw [coordinateEquiv_symm_apply, Matrix.mulVec_single_one]
  change f (b.equivFun.symm (Pi.single i 1) o) = f (b i o)
  have hb := congrFun (Basis.coe_ofEquivFun b.equivFun) i
  rw [Basis.ofEquivFun_equivFun] at hb
  exact congrArg (fun v : O → R => f (v o)) hb.symm

/-- The full basis-vector naturality equation, convenient before applying
an inverse coordinate equivalence on another concrete free module. -/
theorem basis_vector (b : Basis ι R (O → R)) (i : ι) :
    basis f b i = fun o => f (b i o) := funext (basis_apply f b i)

/-- Coordinates of an original vector also base change entrywise. -/
@[simp] theorem basis_repr_map (b : Basis ι R (O → R)) (v : O → R) (i : ι) :
    (basis f b).repr (fun o => f (v o)) i = f (b.repr v i) := by
  rw [basis, Basis.ofEquivFun_repr_apply, coordinateEquiv_apply]
  have h := RingHom.map_mulVec f (LinearMap.toMatrix' b.equivFun.toLinearMap) v i
  rw [LinearMap.toMatrix'_mulVec] at h
  exact h.symm

end Feit.FiniteFunctionBasisBaseChangeR3
