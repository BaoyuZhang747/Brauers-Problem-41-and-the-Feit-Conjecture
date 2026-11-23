import Feit.CenteredGraphConjugacyR3

/-! Actual coefficient and inverse-transpose automorphisms of matrix units.
The form-twisted automorphism is defined for any coefficient ring equivalence
and any invertible form. Its fixed-point equation is the literal Gram
equation; no involutivity of the coefficient automorphism is assumed.
This supplies the group side of the rational graded-pair descent argument. -/

noncomputable section
namespace Feit.MatrixGraphFrobeniusR3
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def inverseTransposeUnit (u : (Matrix I I K)ˣ) : (Matrix I I K)ˣ where
  val := u.inv.transpose
  inv := u.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, u.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, u.inv_val, Matrix.transpose_one]

@[simp] theorem inverseTransposeUnit_val (u : (Matrix I I K)ˣ) :
    (inverseTransposeUnit u).val = u.inv.transpose := rfl

@[simp] theorem inverseTransposeUnit_inv (u : (Matrix I I K)ˣ) :
    (inverseTransposeUnit u).inv = u.val.transpose := rfl

def inverseTranspose : (Matrix I I K)ˣ ≃* (Matrix I I K)ˣ where
  toFun := inverseTransposeUnit
  invFun := inverseTransposeUnit
  left_inv u := by apply Units.ext; exact Matrix.transpose_transpose u.val
  right_inv u := by apply Units.ext; exact Matrix.transpose_transpose u.val
  map_mul' u v := by
    apply Units.ext
    change (v.inv * u.inv).transpose = u.inv.transpose * v.inv.transpose
    exact Matrix.transpose_mul _ _

def coefficients (σ : K ≃+* K) : (Matrix I I K)ˣ ≃* (Matrix I I K)ˣ :=
  Units.mapEquiv σ.mapMatrix.toMulEquiv

@[simp] theorem coefficients_val (σ : K ≃+* K) (u : (Matrix I I K)ˣ) :
    (coefficients σ u).val = u.val.map σ := rfl

@[simp] theorem coefficients_inv (σ : K ≃+* K) (u : (Matrix I I K)ˣ) :
    (coefficients σ u).inv = u.inv.map σ := rfl

/-- In the unitary case σ is the genuine q-power Frobenius over the
algebraic closure, and H is the actual signed form. -/
def twisted (σ : K ≃+* K) (H : (Matrix I I K)ˣ) :
    (Matrix I I K)ˣ ≃* (Matrix I I K)ˣ :=
  ((coefficients σ).trans inverseTranspose).trans (MulAut.conj H⁻¹)

theorem twisted_apply (σ : K ≃+* K) (H u : (Matrix I I K)ˣ) :
    twisted σ H u = H⁻¹ * inverseTranspose (coefficients σ u) * H := by
  simp [twisted]

theorem twisted_val (σ : K ≃+* K) (H u : (Matrix I I K)ˣ) :
    (twisted σ H u).val = H.inv * (u.inv.map σ).transpose * H.val := by
  rw [twisted_apply]
  rfl

theorem twisted_fixed_iff_group (σ : K ≃+* K) (H u : (Matrix I I K)ˣ) :
    twisted σ H u = u ↔ (inverseTranspose (coefficients σ u))⁻¹ * H * u = H := by
  rw [twisted_apply]
  let v := inverseTranspose (coefficients σ u)
  change H⁻¹ * v * H = u ↔ v⁻¹ * H * u = H
  constructor
  · intro h
    calc
      v⁻¹ * H * u = v⁻¹ * H * (H⁻¹ * v * H) := congrArg (fun z => v⁻¹ * H * z) h.symm
      _ = H := by group
  · intro h
    calc
      H⁻¹ * v * H = H⁻¹ * v * (v⁻¹ * H * u) := congrArg (fun z => H⁻¹ * v * z) h.symm
      _ = u := by group

/-- The literal unitary equation is derived from the fixed-point equation. -/
theorem twisted_fixed_iff_gram (σ : K ≃+* K) (H u : (Matrix I I K)ˣ) :
    twisted σ H u = u ↔ (u.val.map σ).transpose * H.val * u.val = H.val := by
  rw [twisted_fixed_iff_group]
  exact Units.ext_iff

end Feit.MatrixGraphFrobeniusR3
