import Feit.CarterOriginalCorrectedActionR16

/-! Internal algebra for conjugating an actual self-intertwiner by a unit
whose covariance is already proved. The original Carter consumer supplies
that unit and covariance from the same corrected D; this does not assume a
new inverse, period, support line or Hecke action. -/
noncomputable section
namespace Feit.CarterUnitConjugateIntertwinerR16

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  (rho : Representation K G V) (phi : MulAut G)
  (U : (Module.End K V)ˣ)
  (hU : ∀ g, U.val * rho g = rho (phi g) * U.val)

include hU in
theorem inverse_covariance (g : G) :
    U.inv * rho g = rho (phi.symm g) * U.inv := by
  have h := hU (phi.symm g)
  rw [phi.apply_symm_apply] at h
  calc
    U.inv * rho g = U.inv * rho g * (U.val * U.inv) := by
      rw [U.val_inv, mul_one]
    _ = U.inv * (rho g * U.val) * U.inv := by simp only [mul_assoc]
    _ = U.inv * (U.val * rho (phi.symm g)) * U.inv := by rw [← h]
    _ = rho (phi.symm g) * U.inv := by
      rw [← mul_assoc, U.inv_val, one_mul]

def conjugate (A : Representation.IntertwiningMap rho rho) :
    Representation.IntertwiningMap rho rho where
  toLinearMap := U.val * A.toLinearMap * U.inv
  isIntertwining' g := by
    change (U.val * A.toLinearMap * U.inv) * rho g =
      rho g * (U.val * A.toLinearMap * U.inv)
    have hA : A.toLinearMap * rho (phi.symm g) =
        rho (phi.symm g) * A.toLinearMap := A.isIntertwining' (phi.symm g)
    have hV := hU (phi.symm g)
    rw [phi.apply_symm_apply] at hV
    calc
      _ = U.val * A.toLinearMap * (U.inv * rho g) := by simp only [mul_assoc]
      _ = U.val * A.toLinearMap * (rho (phi.symm g) * U.inv) := by
        rw [inverse_covariance rho phi U hU]
      _ = U.val * (A.toLinearMap * rho (phi.symm g)) * U.inv := by
        simp only [mul_assoc]
      _ = U.val * (rho (phi.symm g) * A.toLinearMap) * U.inv := by rw [hA]
      _ = (U.val * rho (phi.symm g)) * A.toLinearMap * U.inv := by
        simp only [mul_assoc]
      _ = (rho g * U.val) * A.toLinearMap * U.inv := by rw [hV]
      _ = rho g * (U.val * A.toLinearMap * U.inv) := by simp only [mul_assoc]

theorem conjugate_toLinearMap (A : Representation.IntertwiningMap rho rho) :
    (conjugate rho phi U hU A).toLinearMap = U.val * A.toLinearMap * U.inv := rfl

theorem conjugate_apply (A : Representation.IntertwiningMap rho rho) (v : V) :
    conjugate rho phi U hU A v = U.val (A (U.inv v)) := rfl

end Feit.CarterUnitConjugateIntertwinerR16
