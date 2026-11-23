import Feit.CenteredUnitarySemilinearSupplementR3
import Feit.CenteredStandardUnitaryGroupR3

/-! In the actually constructed identity-Gram coordinates, the corrected
coefficient automorphism is a standard coefficient automorphism followed
by conjugation by an actual standard GU element B=S^-1*T*tau(S).
Both the formula and standard-GU membership are derived from the proved
Gram identities; neither is an automorphism-classification premise. -/

noncomputable section
namespace Feit.CenteredStandardFieldCorrectionR3
open CenteredUnitaryCorrectedGroupsR3 CenteredUnitarySemilinearPairsR3
open CenteredUnitaryCoefficientGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredHermitianStandardIsometryR3 CenteredStandardUnitaryGroupR3
open HermitianIsometryGroupEquivR3 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryFiltrationR2 CenteredUnitaryCayleyR2
open QuadraticFiniteFieldTraceOneR2 FiniteUnitaryFixedMatricesR3
open MatrixGraphFrobeniusR3

section General
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field L]

theorem standard_ratio_gram (σ : L ≃+* L) (H S Q : (Matrix I I L)ˣ)
    (hS : transposeUnit σ S * H * S = 1)
    (hQ : transposeUnit σ Q * H * Q = 1) :
    transposeUnit σ (S⁻¹ * Q) * (S⁻¹ * Q) = 1 := by
  have hH : (transposeUnit σ S)⁻¹ * S⁻¹ = H := by
    calc
      (transposeUnit σ S)⁻¹ * S⁻¹ =
        (transposeUnit σ S)⁻¹ * (transposeUnit σ S * H * S) * S⁻¹ := by rw [hS, mul_one]
      _ = H := by group
  rw [transposeUnit_mul, transposeUnit_inv]
  calc
    transposeUnit σ Q * (transposeUnit σ S)⁻¹ * (S⁻¹ * Q) =
      transposeUnit σ Q * ((transposeUnit σ S)⁻¹ * S⁻¹) * Q := by group
    _ = 1 := by rw [hH]; exact hQ

theorem unitReindex_coefficients (e : I ≃ J) (τ : L ≃+* L) (u : (Matrix I I L)ˣ) :
    unitReindex e (coefficients τ u) = coefficients τ (unitReindex e u) := by
  apply Units.ext
  ext i j
  rfl

end General

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

theorem coefficients_transposeUnit (u : (SourceMatrix K lengths)ˣ) :
    unitsEquiv K lengths τ (transposeUnit (sigma F K hquad).toRingEquiv u) =
      transposeUnit (sigma F K hquad).toRingEquiv (unitsEquiv K lengths τ u) := by
  apply Units.ext
  exact map_sigma_transpose F K hquad lengths τ u.val

/-- Before reindexing, the constructed change between the two standard
isometries is literally S^-1*T*tau(S). -/
def standardCorrectionSource : (SourceMatrix K lengths)ˣ :=
  (sourceIsometry F K hquad lengths)⁻¹ * scaleUnit F K hquad lengths τ *
    unitsEquiv K lengths τ (sourceIsometry F K hquad lengths)

theorem standardCorrectionSource_gram :
    ((standardCorrectionSource F K hquad lengths τ).val.map (sigma F K hquad)).transpose *
      (standardCorrectionSource F K hquad lengths τ).val = 1 := by
  let A := sourceIsometry F K hquad lengths
  let T := scaleUnit F K hquad lengths τ
  let H := hermitianUnit F K hquad lengths
  let σ := (sigma F K hquad).toRingEquiv
  have hA : transposeUnit σ A * H * A = 1 :=
    Units.ext (sourceIsometry_gram F K hquad lengths)
  have hT : transposeUnit σ T * H * T = unitsEquiv K lengths τ H :=
    Units.ext (scaleUnit_gram F K hquad lengths τ)
  have htau := congrArg (unitsEquiv K lengths τ) hA
  simp only [map_mul, map_one] at htau
  rw [coefficients_transposeUnit] at htau
  have hQ : transposeUnit σ (T * unitsEquiv K lengths τ A) * H *
      (T * unitsEquiv K lengths τ A) = 1 := by
    rw [transposeUnit_mul]
    calc
      transposeUnit σ (unitsEquiv K lengths τ A) * transposeUnit σ T * H *
          (T * unitsEquiv K lengths τ A) =
        transposeUnit σ (unitsEquiv K lengths τ A) * (transposeUnit σ T * H * T) *
          unitsEquiv K lengths τ A := by group
      _ = 1 := by rw [hT]; exact htau
  have hB := congrArg Units.val (standard_ratio_gram σ H A
    (T * unitsEquiv K lengths τ A) hA hQ)
  change (transposeUnit σ (A⁻¹ * T * unitsEquiv K lengths τ A) *
    (A⁻¹ * T * unitsEquiv K lengths τ A)).val = (1 : (SourceMatrix K lengths)ˣ).val
  simpa only [mul_assoc] using hB

def standardCorrection : (Matrix (Fin (∑ s, lengths s)) (Fin (∑ s, lengths s)) K)ˣ :=
  unitReindex (standardIndexEquiv lengths) (standardCorrectionSource F K hquad lengths τ)

theorem standardCorrection_mem :
    standardCorrection F K hquad lengths τ ∈ standardGU F K hquad (∑ s, lengths s) := by
  change unitReindex (standardIndexEquiv lengths) _ ∈
    unitaryGroup (sigma F K hquad).toRingEquiv 1
  rw [← map_one (unitReindex (standardIndexEquiv lengths)), reindex_mem_iff,
    mem_unitaryGroup, Units.val_one, mul_one]
  exact standardCorrectionSource_gram F K hquad lengths τ

def correctionInStandardGU : standardGU F K hquad (∑ s, lengths s) :=
  ⟨standardCorrection F K hquad lengths τ, standardCorrection_mem F K hquad lengths τ⟩

theorem source_coordinate_identity (u : (SourceMatrix K lengths)ˣ) :
    (sourceIsometry F K hquad lengths)⁻¹ * correctedUnits F K hquad lengths τ u *
      sourceIsometry F K hquad lengths =
        standardCorrectionSource F K hquad lengths τ *
          unitsEquiv K lengths τ ((sourceIsometry F K hquad lengths)⁻¹ * u *
            sourceIsometry F K hquad lengths) *
          (standardCorrectionSource F K hquad lengths τ)⁻¹ := by
  simp only [standardCorrectionSource, map_mul, map_inv]
  change _ * (scaleUnit F K hquad lengths τ * unitsEquiv K lengths τ u *
    (scaleUnit F K hquad lengths τ)⁻¹) * _ = _
  group

/-- Literal action on the actually standardized original group. The same
B is proved above to belong to the actual identity-Gram standard GU. -/
theorem standardUnitaryEquiv_corrected (u : unitarySubgroup F K hquad lengths) :
    (standardUnitaryEquiv F K hquad lengths
      (correctedUnitary F K hquad lengths τ u)).val =
        standardCorrection F K hquad lengths τ *
          coefficients τ (standardUnitaryEquiv F K hquad lengths u).val *
            (standardCorrection F K hquad lengths τ)⁻¹ := by
  rw [standardUnitaryEquiv_val, standardUnitaryEquiv_val]
  change unitReindex (standardIndexEquiv lengths)
    ((sourceIsometry F K hquad lengths)⁻¹ * correctedUnits F K hquad lengths τ u.val *
      sourceIsometry F K hquad lengths) = _
  rw [source_coordinate_identity, map_mul, map_mul, map_inv]
  rw [show unitsEquiv K lengths τ = coefficients (I := CenteredJordanSumR2.Index lengths) τ from rfl,
    unitReindex_coefficients]
  rfl

end Feit.CenteredStandardFieldCorrectionR3

