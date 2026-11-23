import Feit.CenteredStandardFieldCorrectionR3

/-! Every literal standard-GU semilinear action lifts through the constructed
source isometry to a genuine signed-form semilinear isometry. Thus the source
supplement consumes arbitrary standard GU matrices, not a supplied form or
character-preservation conclusion. -/

noncomputable section
namespace Feit.CenteredStandardSemilinearLiftR3
open CenteredStandardFieldCorrectionR3 CenteredUnitaryCorrectedGroupsR3
open CenteredUnitarySemilinearPairsR3 CenteredUnitaryCoefficientGroupsR3
open CenteredHermitianStandardIsometryR3 CenteredStandardUnitaryGroupR3
open HermitianIsometryGroupEquivR3 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryCayleyR2
open QuadraticFiniteFieldTraceOneR2 FiniteUnitaryFixedMatricesR3
open MatrixGraphFrobeniusR3 CenteredStringHermitianR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

def sourceMatrix (B : standardGU F K hquad (∑ s, lengths s)) : (SourceMatrix K lengths)ˣ :=
  (unitReindex (standardIndexEquiv lengths)).symm B.val

theorem sourceMatrix_gram (B : standardGU F K hquad (∑ s, lengths s)) :
    transposeUnit (sigma F K hquad).toRingEquiv (sourceMatrix F K hquad lengths B) *
      sourceMatrix F K hquad lengths B = 1 := by
  have hB : B.val ∈ unitaryGroup (sigma F K hquad).toRingEquiv 1 := B.property
  have hm := (reindex_mem_iff (standardIndexEquiv lengths)
    (sigma F K hquad).toRingEquiv 1 (sourceMatrix F K hquad lengths B)).mp
      (by simpa only [sourceMatrix, MulEquiv.apply_symm_apply, map_one] using hB)
  rw [mem_unitaryGroup, Units.val_one, mul_one] at hm
  exact Units.ext hm

def sourceSemilinearUnit (B : standardGU F K hquad (∑ s, lengths s)) :
    (SourceMatrix K lengths)ˣ :=
  sourceIsometry F K hquad lengths * sourceMatrix F K hquad lengths B *
    (unitsEquiv K lengths τ (sourceIsometry F K hquad lengths))⁻¹

theorem sourceSemilinearUnit_gram (B : standardGU F K hquad (∑ s, lengths s)) :
    ((sourceSemilinearUnit F K hquad lengths τ B).val.map (sigma F K hquad)).transpose *
      hermitianForm F K hquad lengths * (sourceSemilinearUnit F K hquad lengths τ B).val =
        transformedForm F K hquad lengths τ := by
  let A := sourceIsometry F K hquad lengths
  let b := sourceMatrix F K hquad lengths B
  let Q := unitsEquiv K lengths τ A
  let H := hermitianUnit F K hquad lengths
  let σ := (sigma F K hquad).toRingEquiv
  have hA : transposeUnit σ A * H * A = 1 :=
    Units.ext (sourceIsometry_gram F K hquad lengths)
  have hb : transposeUnit σ b * b = 1 := sourceMatrix_gram F K hquad lengths B
  have hQ := congrArg (unitsEquiv K lengths τ) hA
  simp only [map_mul, map_one] at hQ
  rw [coefficients_transposeUnit] at hQ
  have hH : (transposeUnit σ Q)⁻¹ * Q⁻¹ = unitsEquiv K lengths τ H := by
    calc
      (transposeUnit σ Q)⁻¹ * Q⁻¹ =
        (transposeUnit σ Q)⁻¹ * (transposeUnit σ Q * unitsEquiv K lengths τ H * Q) * Q⁻¹ := by
          rw [hQ, mul_one]
      _ = unitsEquiv K lengths τ H := by group
  change (transposeUnit σ (A * b * Q⁻¹) * H * (A * b * Q⁻¹)).val =
    (unitsEquiv K lengths τ H).val
  congr 1
  rw [transposeUnit_mul, transposeUnit_mul, transposeUnit_inv]
  calc
    (transposeUnit σ Q)⁻¹ * (transposeUnit σ b * transposeUnit σ A) * H * (A * b * Q⁻¹) =
      (transposeUnit σ Q)⁻¹ * transposeUnit σ b * (transposeUnit σ A * H * A) * b * Q⁻¹ := by group
    _ = (transposeUnit σ Q)⁻¹ * Q⁻¹ := by
      rw [hA, mul_one]
      simpa only [mul_assoc, mul_one] using
        congrArg (fun x => (transposeUnit σ Q)⁻¹ * x * Q⁻¹) hb
    _ = unitsEquiv K lengths τ H := hH

/-- The original matrix formula in the actual standard coordinates. -/
theorem sourceSemilinearUnit_coordinates
    (B : standardGU F K hquad (∑ s, lengths s)) (u : (SourceMatrix K lengths)ˣ) :
    unitReindex (standardIndexEquiv lengths)
      ((sourceIsometry F K hquad lengths)⁻¹ *
        (sourceSemilinearUnit F K hquad lengths τ B * unitsEquiv K lengths τ u *
          (sourceSemilinearUnit F K hquad lengths τ B)⁻¹) * sourceIsometry F K hquad lengths) =
        B.val * coefficients τ (unitReindex (standardIndexEquiv lengths)
          ((sourceIsometry F K hquad lengths)⁻¹ * u * sourceIsometry F K hquad lengths)) * B.val⁻¹ := by
  have h : (sourceIsometry F K hquad lengths)⁻¹ *
      (sourceSemilinearUnit F K hquad lengths τ B * unitsEquiv K lengths τ u *
        (sourceSemilinearUnit F K hquad lengths τ B)⁻¹) * sourceIsometry F K hquad lengths =
      sourceMatrix F K hquad lengths B * unitsEquiv K lengths τ
        ((sourceIsometry F K hquad lengths)⁻¹ * u * sourceIsometry F K hquad lengths) *
          (sourceMatrix F K hquad lengths B)⁻¹ := by
    simp only [sourceSemilinearUnit, map_mul, map_inv]
    group
  rw [h, map_mul, map_mul, map_inv]
  rw [show unitsEquiv K lengths τ = coefficients (I := CenteredJordanSumR2.Index lengths) τ from rfl,
    unitReindex_coefficients]
  simp only [sourceMatrix, MulEquiv.apply_symm_apply]

end Feit.CenteredStandardSemilinearLiftR3

