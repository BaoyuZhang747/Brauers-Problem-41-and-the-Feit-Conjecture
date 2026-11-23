import Feit.MarkedUnitaryDeterminantR6
import Feit.MarkedUnitaryLeviDeterminantR6

/-! The actual paired general-linear block in standard GU of twice the
dimension. The second block is the inverse conjugate transpose, and the
standard coordinates use the previously constructed hyperbolic isometry.
No arbitrary form equivalence or geometric torus identification is assumed. -/

noncomputable section
namespace Feit.UnitaryPairedRegularEmbeddingR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryLeviDeterminantR6 CenteredStandardUnitaryGroupR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (s : ℕ)

def pairedHom : Matrix.GeneralLinearGroup (Fin s) K →* standardGU F K hquad (2*s) :=
  ((standardEquiv F K hquad s 0).toMonoidHom.comp
    (MarkedUnitaryDeterminantR6.leviInclusion F K hquad s 0)).comp
    ((inverseHom F K hquad s 0).comp ((MonoidHom.id _).prod 1))

theorem pairedHom_injective : Function.Injective (pairedHom F K hquad s) := by
  intro A B h
  have hh := (standardEquiv F K hquad s 0).injective h
  have hl : inverseHom F K hquad s 0 (A,1)=inverseHom F K hquad s 0 (B,1) :=
    Subtype.ext (congrArg (fun g : hyperbolicGU F K hquad s 0 => g.val) hh)
  exact congrArg Prod.fst ((leviEquiv F K hquad s 0).symm.injective hl)

theorem pairedHom_matrix_det (A : Matrix.GeneralLinearGroup (Fin s) K) :
    (pairedHom F K hquad s A).val.val.det=
      A.val.det / QuadraticFiniteFieldTraceOneR2.sigma F K hquad A.val.det := by
  change (standardEquiv F K hquad s 0
    (MarkedUnitaryDeterminantR6.leviInclusion F K hquad s 0
      (inverseHom F K hquad s 0 (A,1)))).val.val.det=_
  rw [MarkedUnitaryDeterminantR6.standardEquiv_det]
  change (inverseHom F K hquad s 0 (A,1)).val.val.det=_
  rw [inverseHom_matrix_det]
  simp

theorem pairedHom_det (A : Matrix.GeneralLinearGroup (Fin s) K) :
    (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (2*s)
      (pairedHom F K hquad s A)).val=
        Matrix.GeneralLinearGroup.det A / sigmaUnits F K hquad (Matrix.GeneralLinearGroup.det A) := by
  apply Units.ext
  simpa only [StandardUnitaryDeterminantQuotientR3.determinantHom_matrix_value,
    Units.val_div_eq_div_val,sigmaUnits_val,Matrix.GeneralLinearGroup.val_det_apply] using
      pairedHom_matrix_det F K hquad s A

end Feit.UnitaryPairedRegularEmbeddingR6
