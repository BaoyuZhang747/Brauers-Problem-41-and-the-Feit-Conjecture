import Feit.MarkedUnitaryLeviFactorsR6
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The determinant of the actual paired unitary Levi. The second outside
block is inverse conjugate transpose, so its contribution is the inverse
quadratic conjugate of the first determinant. The middle rank may be zero.
No determinant identity or character comparison is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryLeviDeterminantR6
open Matrix MarkedLinearLeviFactorsR6 MarkedUnitaryLeviFactorsR6
open QuadraticFiniteFieldTraceOneR2 CenteredStandardUnitaryGroupR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)

def sigmaUnits : Kˣ ≃* Kˣ := Units.mapEquiv (sigma F K hquad).toMulEquiv

@[simp] theorem sigmaUnits_val (a : Kˣ) :
    (sigmaUnits F K hquad a:K)=sigma F K hquad (a:K) := rfl

theorem pairedAuto_det {I : Type*} [Fintype I] [DecidableEq I]
    (A : (Matrix I I K)ˣ) :
    GeneralLinearGroup.det (pairedAuto F K hquad I A)=
      (sigmaUnits F K hquad (GeneralLinearGroup.det A))⁻¹ := by
  apply Units.ext
  change ((A.inv.map (sigma F K hquad)).transpose).det=
    sigma F K hquad A.inv.det
  rw [Matrix.det_transpose]
  exact ((sigma F K hquad).map_det A.inv).symm

theorem pairedAuto_matrix_det {I : Type*} [Fintype I] [DecidableEq I]
    (A : (Matrix I I K)ˣ) :
    (pairedAuto F K hquad I A).val.det=(sigma F K hquad A.val.det)⁻¹ := by
  simpa only [Units.val_inv_eq_inv_val,GeneralLinearGroup.val_det_apply,
    sigmaUnits_val] using
    congrArg (fun z:Kˣ => (z:K)) (pairedAuto_det F K hquad A)

theorem assemble_det (l v : ℕ) (g : Factors K l v) :
    GeneralLinearGroup.det (assembleUnit K l v g)=
      GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2.1 *
        GeneralLinearGroup.det g.2.2 := by
  apply Units.ext
  change (assemble K l v g.1.val g.2.1.val g.2.2.val).det=_
  simp only [assemble,Matrix.det_fromBlocks_zero₂₁,Units.val_mul,
    GeneralLinearGroup.val_det_apply,mul_assoc]

theorem inverseHom_det (l v : ℕ)
    (A : (Matrix (Fin l) (Fin l) K)ˣ) (B : standardGU F K hquad v) :
    GeneralLinearGroup.det (inverseHom F K hquad l v (A,B)).val=
      GeneralLinearGroup.det A / sigmaUnits F K hquad (GeneralLinearGroup.det A) *
        GeneralLinearGroup.det B.val := by
  change GeneralLinearGroup.det (assembleUnit K l v (pairedFactors F K hquad l v (A,B)))=_
  rw [assemble_det]
  change GeneralLinearGroup.det A * GeneralLinearGroup.det B.val *
    GeneralLinearGroup.det (pairedAuto F K hquad (Fin l) A)=_
  rw [pairedAuto_det,div_eq_mul_inv]
  ac_rfl

theorem inverseHom_matrix_det (l v : ℕ)
    (A : (Matrix (Fin l) (Fin l) K)ˣ) (B : standardGU F K hquad v) :
    (inverseHom F K hquad l v (A,B)).val.val.det=
      A.val.det / sigma F K hquad A.val.det * B.val.val.det := by
  simpa only [Units.val_mul,Units.val_div_eq_div_val,GeneralLinearGroup.val_det_apply,
    sigmaUnits_val] using
    congrArg (fun z:Kˣ => (z:K)) (inverseHom_det F K hquad l v A B)

theorem levi_det (l v : ℕ) (g : unitaryLevi F K hquad l v) :
    GeneralLinearGroup.det g.val=
      GeneralLinearGroup.det (firstFactor F K hquad l v g) /
        sigmaUnits F K hquad (GeneralLinearGroup.det (firstFactor F K hquad l v g)) *
        GeneralLinearGroup.det (middleFactor F K hquad l v g).val := by
  have h := inverseHom_det F K hquad l v
    (firstFactor F K hquad l v g) (middleFactor F K hquad l v g)
  have he : inverseHom F K hquad l v
      (firstFactor F K hquad l v g,middleFactor F K hquad l v g)=g :=
    (MarkedUnitaryLeviFactorsR6.leviEquiv F K hquad l v).symm_apply_apply g
  rwa [he] at h

theorem determinant_line (l v : ℕ) {C : Type*} [CommGroup C]
    (ell : Kˣ →* C) (A : (Matrix (Fin l) (Fin l) K)ˣ)
    (B : standardGU F K hquad v) :
    ell (GeneralLinearGroup.det (inverseHom F K hquad l v (A,B)).val)=
      ell (GeneralLinearGroup.det A / sigmaUnits F K hquad (GeneralLinearGroup.det A)) *
        ell (GeneralLinearGroup.det B.val) := by
  rw [inverseHom_det,map_mul]

end Feit.MarkedUnitaryLeviDeterminantR6
