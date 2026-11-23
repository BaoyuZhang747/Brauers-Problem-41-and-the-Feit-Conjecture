import Feit.CenteredHermitianFormCorrectionR3
import Feit.CenteredUnitaryFixedPointsR3
import Feit.CenteredUnitaryTransvectionsR3
import Feit.FiniteHeisenbergIsomorphismR3

/-! The actual coefficient automorphism followed by the constructed
norm-lift change of form is an automorphism of the original signed unitary
group, its determinant-one subgroup, and every positive filtration group.
The norm lift and all preservation properties are proved, not supplied. -/

noncomputable section
namespace Feit.CenteredUnitaryCorrectedGroupsR3
open MatrixGraphFrobeniusR3 CenteredUnitaryCayleyR2 CenteredStringHermitianR2
open CenteredUnitaryCoefficientGroupsR3 CenteredHermitianFormCorrectionR3
open CenteredUnitaryFiltrationR2 CenteredSignedDatumFrobeniusR3
open CenteredUnitaryTransvectionsR3 QuadraticFiniteFieldTraceOneR2

section Gram
variable {I L : Type*} [Fintype I] [DecidableEq I] [Field L]

def transposeUnit (σ : L ≃+* L) (u : (Matrix I I L)ˣ) : (Matrix I I L)ˣ :=
  (inverseTranspose (MatrixGraphFrobeniusR3.coefficients σ u))⁻¹

@[simp] theorem transposeUnit_val (σ : L ≃+* L) (u : (Matrix I I L)ˣ) :
    (transposeUnit σ u).val = (u.val.map σ).transpose := rfl

theorem conjugate_gram_iff (σ : L ≃+* L) (T H u : (Matrix I I L)ˣ) :
    transposeUnit σ (T * u * T⁻¹) * H * (T * u * T⁻¹) = H ↔
      transposeUnit σ u * (transposeUnit σ T * H * T) * u =
        transposeUnit σ T * H * T := by
  have hs : transposeUnit σ (T * u * T⁻¹) =
      (transposeUnit σ T)⁻¹ * transposeUnit σ u * transposeUnit σ T := by
    simp [transposeUnit, map_mul, map_inv, mul_assoc]
  rw [hs]
  constructor
  · intro h
    calc
      transposeUnit σ u * (transposeUnit σ T * H * T) * u =
        transposeUnit σ T * ((transposeUnit σ T)⁻¹ * transposeUnit σ u *
          transposeUnit σ T * H * (T * u * T⁻¹)) * T := by group
      _ = transposeUnit σ T * H * T := by rw [h]
  · intro h
    calc
      (transposeUnit σ T)⁻¹ * transposeUnit σ u * transposeUnit σ T * H *
          (T * u * T⁻¹) = (transposeUnit σ T)⁻¹ *
            (transposeUnit σ u * (transposeUnit σ T * H * T) * u) * T⁻¹ := by group
      _ = H := by rw [h]; group

end Gram

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (τ : K ≃+* K)

theorem correction_unitary_iff (u : (SourceMatrix K lengths)ˣ) :
    IsHUnitary F K hquad lengths (correction F K hquad lengths τ u).val ↔
      (u.val.map (sigma F K hquad)).transpose * transformedForm F K hquad lengths τ *
        u.val = transformedForm F K hquad lengths τ := by
  let T := scaleUnit F K hquad lengths τ
  let H := hermitianUnit F K hquad lengths
  let σ := (sigma F K hquad).toRingEquiv
  have hg : transposeUnit σ T * H * T = unitsEquiv K lengths τ H :=
    Units.ext (scaleUnit_gram F K hquad lengths τ)
  rw [isHUnitary_iff_gram F K hquad lengths _ (correction F K hquad lengths τ u).isUnit]
  change ((transposeUnit σ (T * u * T⁻¹) * H * (T * u * T⁻¹)).val = H.val) ↔ _
  rw [← Units.ext_iff, conjugate_gram_iff, hg, Units.ext_iff]
  rfl

/-- The corrected automorphism on actual matrix units. -/
def correctedUnits : MulAut (SourceMatrix K lengths)ˣ :=
  (unitsEquiv K lengths τ).trans (correction F K hquad lengths τ)

@[simp] theorem correctedUnits_val (u : (SourceMatrix K lengths)ˣ) :
    (correctedUnits F K hquad lengths τ u).val =
      (scaleUnit F K hquad lengths τ).val * u.val.map τ *
        ((scaleUnit F K hquad lengths τ)⁻¹).val := rfl

theorem corrected_unitary_iff (u : (SourceMatrix K lengths)ˣ) :
    IsHUnitary F K hquad lengths (correctedUnits F K hquad lengths τ u).val ↔
      IsHUnitary F K hquad lengths u.val := by
  exact (correction_unitary_iff F K hquad lengths τ (unitsEquiv K lengths τ u)).trans
    (coefficient_unitary_iff_gram F K hquad lengths τ u).symm

theorem corrected_mem_unitary_iff (u : (SourceMatrix K lengths)ˣ) :
    correctedUnits F K hquad lengths τ u ∈ unitarySubgroup F K hquad lengths ↔
      u ∈ unitarySubgroup F K hquad lengths := by
  rw [mem_unitarySubgroup, mem_unitarySubgroup, corrected_unitary_iff]

def correctedUnitary : MulAut (unitarySubgroup F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (correctedUnits F K hquad lengths τ)
    (corrected_mem_unitary_iff F K hquad lengths τ)

theorem corrected_mem_filtration_iff (a : ℤ) (ha : 0 < a)
    (u : (SourceMatrix K lengths)ˣ) :
    correctedUnits F K hquad lengths τ u ∈ unitaryFiltration F K hquad lengths a ha ↔
      u ∈ unitaryFiltration F K hquad lengths a ha := by
  rw [mem_unitaryFiltration, mem_unitaryFiltration, corrected_unitary_iff]
  apply and_congr_right
  intro _
  change (correction F K hquad lengths τ (unitsEquiv K lengths τ u)).val - 1 ∈ _ ↔ _
  rw [correction_sub_one, conjugate_mem_filtration_iff]
  change u.val.map τ - 1 ∈ _ ↔ _
  rw [← map_sub_one, CenteredUnitaryCoefficientGroupsR3.map_mem_filtration_iff]

def correctedFiltration (a : ℤ) (ha : 0 < a) :
    MulAut (unitaryFiltration F K hquad lengths a ha) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (correctedUnits F K hquad lengths τ)
    (corrected_mem_filtration_iff F K hquad lengths τ a ha)

@[simp] theorem correctedFiltration_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (correctedFiltration F K hquad lengths τ a ha u).val =
      correctedUnits F K hquad lengths τ u.val := rfl

theorem corrected_det (u : (SourceMatrix K lengths)ˣ) :
    Matrix.det (correctedUnits F K hquad lengths τ u).val = τ (Matrix.det u.val) := by
  rw [correctedUnits_val, Matrix.det_mul, Matrix.det_mul]
  have hinv : Matrix.det (scaleUnit F K hquad lengths τ).val *
      Matrix.det ((scaleUnit F K hquad lengths τ)⁻¹).val = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [mul_right_comm, hinv, one_mul]
  exact (RingHom.map_det τ.toRingHom u.val).symm

theorem corrected_mem_special_iff (u : (SourceMatrix K lengths)ˣ) :
    correctedUnits F K hquad lengths τ u ∈ specialUnitarySubgroup F K hquad lengths ↔
      u ∈ specialUnitarySubgroup F K hquad lengths := by
  rw [mem_specialUnitarySubgroup, mem_specialUnitarySubgroup, corrected_unitary_iff, corrected_det]
  constructor
  · rintro ⟨hu, hd⟩
    exact ⟨hu, τ.injective (hd.trans τ.map_one.symm)⟩
  · rintro ⟨hu, hd⟩
    exact ⟨hu, (congrArg τ hd).trans τ.map_one⟩

def correctedSpecialUnitary : MulAut (specialUnitarySubgroup F K hquad lengths) :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (correctedUnits F K hquad lengths τ)
    (corrected_mem_special_iff F K hquad lengths τ)

@[simp] theorem correctedSpecialUnitary_val (u : specialUnitarySubgroup F K hquad lengths) :
    (correctedSpecialUnitary F K hquad lengths τ u).val.val =
      (scaleUnit F K hquad lengths τ).val * u.val.val.map τ *
        ((scaleUnit F K hquad lengths τ)⁻¹).val := rfl

end Feit.CenteredUnitaryCorrectedGroupsR3
