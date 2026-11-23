import Feit.FiniteFunctionBasisBaseChangeR3

/-! Finite products of actual function-module bases. The product matrices
of the original coordinate equivalences and their inverses are proved to
be inverse by finite sum/product distributivity. Basis values and the
coordinates of decomposable functions are literal products. -/

noncomputable section
namespace Feit.FiniteProductFunctionBasisR3
open Module Matrix
open scoped BigOperators

variable {R O : Type*} [CommRing R] [Fintype O]
    {A I J : O → Type*} [∀ o, Fintype (A o)] [∀ o, Fintype (I o)]
    [∀ o, Fintype (J o)]

local instance {T : Type*} : DecidableEq T := Classical.decEq _

/-- The matrix with entries the products of entries in the given factors. -/
def productMatrix (M : ∀ o, Matrix (A o) (I o) R) :
    Matrix (∀ o, A o) (∀ o, I o) R := fun a i => ∏ o, M o (a o) (i o)

omit [∀ o, Fintype (A o)] [∀ o, Fintype (J o)] in
theorem productMatrix_mul (M : ∀ o, Matrix (A o) (I o) R)
    (N : ∀ o, Matrix (I o) (J o) R) :
    productMatrix (fun o => M o * N o) = productMatrix M * productMatrix N := by
  ext a j
  simpa only [productMatrix, Matrix.mul_apply, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun o i => M o (a o) i * N o i (j o)))

theorem productMatrix_one :
    productMatrix (fun o => (1 : Matrix (A o) (A o) R)) = 1 := by
  ext a b
  simp only [productMatrix, Matrix.one_apply, Fintype.prod_boole]
  simp only [← funext_iff]

omit [∀ o, Fintype (I o)] in
theorem productMatrix_mulVec (M : ∀ o, Matrix (I o) (A o) R)
    (v : ∀ o, A o → R) (i : ∀ o, I o) :
    (productMatrix M *ᵥ (fun a => ∏ o, v o (a o))) i =
      ∏ o, (M o *ᵥ v o) (i o) := by
  simpa only [productMatrix, Matrix.mulVec, dotProduct, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun o a => M o (i o) a * v o a)).symm

variable (e : ∀ o, (A o → R) ≃ₗ[R] (I o → R))

theorem product_inverse_left :
    productMatrix (fun o => LinearMap.toMatrix' (e o).symm.toLinearMap) *
      productMatrix (fun o => LinearMap.toMatrix' (e o).toLinearMap) = 1 := by
  rw [← productMatrix_mul]
  simp_rw [FiniteFunctionBasisBaseChangeR3.inverse_matrices_left]
  exact productMatrix_one

theorem product_inverse_right :
    productMatrix (fun o => LinearMap.toMatrix' (e o).toLinearMap) *
      productMatrix (fun o => LinearMap.toMatrix' (e o).symm.toLinearMap) = 1 := by
  rw [← productMatrix_mul]
  simp_rw [FiniteFunctionBasisBaseChangeR3.inverse_matrices_right]
  exact productMatrix_one

def coordinateEquiv : ((∀ o, A o) → R) ≃ₗ[R] ((∀ o, I o) → R) :=
  Matrix.toLin'OfInv (product_inverse_left e) (product_inverse_right e)

@[simp] theorem coordinateEquiv_apply (v : (∀ o, A o) → R) :
    coordinateEquiv e v =
      productMatrix (fun o => LinearMap.toMatrix' (e o).toLinearMap) *ᵥ v := rfl

@[simp] theorem coordinateEquiv_symm_apply (v : (∀ o, I o) → R) :
    (coordinateEquiv e).symm v =
      productMatrix (fun o => LinearMap.toMatrix' (e o).symm.toLinearMap) *ᵥ v := rfl

variable (b : ∀ o, Basis (I o) R (A o → R))

/-- The actual basis indexed by choices of one basis vector in each factor. -/
def basis : Basis (∀ o, I o) R ((∀ o, A o) → R) :=
  Basis.ofEquivFun (coordinateEquiv (fun o => (b o).equivFun))

@[simp] theorem basis_apply (i : ∀ o, I o) (a : ∀ o, A o) :
    basis b i a = ∏ o, b o (i o) (a o) := by
  rw [basis, Basis.coe_ofEquivFun]
  change (coordinateEquiv (fun o => (b o).equivFun)).symm (Pi.single i 1) a = _
  rw [coordinateEquiv_symm_apply, Matrix.mulVec_single_one]
  change (∏ o, (b o).equivFun.symm (Pi.single (i o) 1) (a o)) = _
  apply Finset.prod_congr rfl
  intro o _
  have hb := congrFun (Basis.coe_ofEquivFun (b o).equivFun) (i o)
  rw [Basis.ofEquivFun_equivFun] at hb
  exact congrFun hb.symm (a o)

theorem basis_vector (i : ∀ o, I o) :
    basis b i = fun a => ∏ o, b o (i o) (a o) := funext (basis_apply b i)

/-- Coordinates of a product function are products of the original coordinates. -/
@[simp] theorem basis_repr_product (v : ∀ o, A o → R) (i : ∀ o, I o) :
    (basis b).repr (fun a => ∏ o, v o (a o)) i = ∏ o, (b o).repr (v o) (i o) := by
  rw [basis, Basis.ofEquivFun_repr_apply, coordinateEquiv_apply, productMatrix_mulVec]
  simp only [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Basis.equivFun_apply]

end Feit.FiniteProductFunctionBasisR3
