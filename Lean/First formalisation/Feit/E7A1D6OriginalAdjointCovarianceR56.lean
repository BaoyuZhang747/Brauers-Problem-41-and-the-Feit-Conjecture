import Feit.E7A1D6OriginalAdjointProjectionR56

/-! The positive field action on the SAME original adjoint quotient.
The geometric quotient square and the two actual finite-model actor squares
imply covariance of the constructed finite projection. No covariance of
that finite projection or invariance of the nonlinear character is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalAdjointCovarianceR56
open E8RealOddOriginalFixedQuotientR50 (fixed)
open E7A1D6OriginalAdjointProjectionR56 (fixedProjection originalProjection)

variable {Lbar Hbar L H : Type*} [Group Lbar] [Group Hbar] [Group L] [Group H]
  (q : Lbar →* Hbar) (F : Lbar →* Lbar) (FH : Hbar →* Hbar)
  (hcov : ∀ x, q (F x) = FH (q x))
  (eL : L ≃* fixed F) (eH : fixed FH ≃* H)
  (u : Lbar →* Lbar) (v : Hbar →* Hbar)
  (alpha : MulAut L) (beta : MulAut H)
  (hpositive : ∀ x, q (u x) = v (q x))
  (hleft : ∀ l, (eL (alpha l)).val = u (eL l).val)
  (hright : ∀ h, (eH.symm (beta h)).val = v (eH.symm h).val)

include hpositive hleft hright in
/-- The literal same-model projection intertwines the actual field actors. -/
theorem originalProjection_covariant (l : L) :
    originalProjection q F FH hcov eL eH (alpha l) =
      beta (originalProjection q F FH hcov eL eH l) := by
  apply eH.symm.injective
  apply Subtype.ext
  change (eH.symm (eH (fixedProjection q F FH hcov (eL (alpha l))))).val =
    (eH.symm (beta (eH (fixedProjection q F FH hcov (eL l))))).val
  rw [eH.symm_apply_apply]
  change q (eL (alpha l)).val =
    (eH.symm (beta (eH (fixedProjection q F FH hcov (eL l))))).val
  rw [hleft, hpositive, hright, eH.symm_apply_apply]
  rfl

end Feit.E7A1D6OriginalAdjointCovarianceR56
