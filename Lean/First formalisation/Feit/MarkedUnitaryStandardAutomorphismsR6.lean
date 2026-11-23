import Feit.MarkedUnitaryAutomorphismsR6
import Feit.MarkedUnitaryDeterminantR6
import Feit.CenteredStandardFieldCorrectionR3
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! The marked field automorphism in genuine standard coordinates is an
actual standard coefficient automorphism followed by the explicit unitary
correction S^-1*tau(S). This also retains the determinant-one restriction. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardAutomorphismsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedUnitaryHyperbolicFormR6
open MarkedUnitaryAutomorphismsR6 MatrixGraphFrobeniusR3 QuadraticFiniteFieldTraceOneR2
open CenteredUnitaryCorrectedGroupsR3 HermitianIsometryGroupEquivR3
open CenteredStandardFieldCorrectionR3 FiniteUnitaryFixedMatricesR3
open CenteredStandardUnitaryGroupR3 MarkedUnitaryDeterminantR6
open FiniteHeisenbergIsomorphismR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ) (τ : K ≃+* K)

theorem coefficients_form : coefficients τ (formUnit K l v) = formUnit K l v := by
  apply Units.ext
  ext i j
  simp [MatrixPermutationConjugationR3.permutationUnit_apply,
    formUnit, Matrix.map_apply, -sigma_apply]

theorem coefficients_transpose (g : ambient K l v) :
    coefficients τ (transposeUnit (sigma F K hquad).toRingEquiv g) =
      transposeUnit (sigma F K hquad).toRingEquiv (coefficients τ g) := by
  apply Units.ext
  ext i j
  exact (CenteredUnitaryCoefficientGroupsR3.sigma_commute F K hquad τ (g.val j i)).symm

def correctionSource : ambient K l v :=
  (isometry F K hquad l v)⁻¹ * coefficients τ (isometry F K hquad l v)

theorem correctionSource_gram :
    transposeUnit (sigma F K hquad).toRingEquiv (correctionSource F K hquad l v τ) *
      correctionSource F K hquad l v τ = 1 := by
  have hS : transposeUnit (sigma F K hquad).toRingEquiv (isometry F K hquad l v) *
      formUnit K l v * isometry F K hquad l v = 1 := Units.ext (isometry_gram F K hquad l v)
  have hQ := congrArg (coefficients τ) hS
  simp only [map_mul, map_one] at hQ
  rw [coefficients_transpose, coefficients_form] at hQ
  exact standard_ratio_gram (sigma F K hquad).toRingEquiv (formUnit K l v)
    (isometry F K hquad l v) (coefficients τ (isometry F K hquad l v)) hS hQ

def correction : (Matrix (Fin (2*l+v)) (Fin (2*l+v)) K)ˣ :=
  unitReindex (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v) (correctionSource F K hquad l v τ)

theorem correction_mem : correction F K hquad l v τ ∈ standardGU F K hquad (2*l+v) := by
  change unitReindex (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v) _ ∈
    unitaryGroup (sigma F K hquad).toRingEquiv 1
  rw [← map_one (unitReindex (MarkedUnitaryHyperbolicFormR6.standardIndexEquiv l v)), reindex_mem_iff,
    mem_unitaryGroup, Units.val_one, mul_one]
  exact congrArg Units.val (correctionSource_gram F K hquad l v τ)

def correctionInGU : standardGU F K hquad (2*l+v) :=
  ⟨correction F K hquad l v τ, correction_mem F K hquad l v τ⟩

theorem coordinate_identity (g : ambient K l v) :
    (isometry F K hquad l v)⁻¹ * coefficients τ g * isometry F K hquad l v =
      correctionSource F K hquad l v τ *
        coefficients τ ((isometry F K hquad l v)⁻¹ * g * isometry F K hquad l v) *
        (correctionSource F K hquad l v τ)⁻¹ := by
  simp only [correctionSource, map_mul, map_inv]
  group

theorem standardEquiv_coefficients (g : hyperbolicGU F K hquad l v) :
    (standardEquiv F K hquad l v (coefficientAutomorphism F K hquad l v τ g)).val =
      correction F K hquad l v τ * coefficients τ (standardEquiv F K hquad l v g).val *
        (correction F K hquad l v τ)⁻¹ := by
  rw [standardEquiv_val, standardEquiv_val, coefficientAutomorphism_val]
  rw [coordinate_identity, map_mul, map_mul, map_inv, unitReindex_coefficients]
  rfl

def standardAutomorphism : MulAut (standardGU F K hquad (2*l+v)) :=
  ((standardEquiv F K hquad l v).symm.trans
    (coefficientAutomorphism F K hquad l v τ)).trans (standardEquiv F K hquad l v)

theorem standardAutomorphism_semilinear : standardAutomorphism F K hquad l v τ =
    (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad (2*l+v) τ).trans
      (MulAut.conj (correctionInGU F K hquad l v τ)) := by
  apply MulEquiv.ext
  intro g
  apply Subtype.ext
  change (standardEquiv F K hquad l v
    (coefficientAutomorphism F K hquad l v τ ((standardEquiv F K hquad l v).symm g))).val = _
  rw [standardEquiv_coefficients, MulEquiv.apply_symm_apply]
  rfl

theorem standardAutomorphism_mem_generated : standardAutomorphism F K hquad l v τ ∈
    StandardGeneralUnitaryAutomorphismsR3.generated F K hquad (2*l+v) := by
  rw [standardAutomorphism_semilinear]
  exact (StandardGeneralUnitaryAutomorphismsR3.generated F K hquad (2*l+v)).mul_mem
    (StandardGeneralUnitaryAutomorphismsR3.conjugation_mem F K hquad (2*l+v)
      (correctionInGU F K hquad l v τ))
    (StandardGeneralUnitaryAutomorphismsR3.coefficients_mem F K hquad (2*l+v) τ)

theorem special_mem_iff (g : hyperbolicGU F K hquad l v) :
    coefficientAutomorphism F K hquad l v τ g ∈ special F K hquad l v ↔
      g ∈ special F K hquad l v := by
  rw [mem_special_iff, mem_special_iff, coefficientAutomorphism_val]
  exact MarkedLinearCoefficientAutomorphismsR6.determinant_one_iff K l v τ g.val

def specialAutomorphism : MulAut (special F K hquad l v) :=
  restriction _ _ (coefficientAutomorphism F K hquad l v τ) (special_mem_iff F K hquad l v τ)

theorem specialAutomorphism_val (g : special F K hquad l v) :
    (specialAutomorphism F K hquad l v τ g).val = coefficientAutomorphism F K hquad l v τ g.val := rfl

end Feit.MarkedUnitaryStandardAutomorphismsR6
