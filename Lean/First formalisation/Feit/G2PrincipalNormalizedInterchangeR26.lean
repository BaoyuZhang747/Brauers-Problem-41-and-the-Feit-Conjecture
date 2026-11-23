import Feit.G2PrincipalAbsoluteIrreducibilityR26
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic

/-! A single chosen square root and the literal normalized interchange matrix.
All coefficient responses act on this same matrix; no original flag-module
or constituent-extension identification is supplied by this calculation. -/
noncomputable section
namespace Feit.G2PrincipalNormalizedInterchangeR26
open Feit.G2PrincipalHeckeMatricesR26 Feit.G2PrincipalAbsoluteIrreducibilityR26
open scoped Matrix

abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ

def scalar (q ε : ℚ) : ℚ := (2 + ε) * q
def root (q ε : ℚ) : ℂ := (Real.sqrt (scalar q ε : ℝ) : ℂ)
def normalized (q ε : ℚ) : CMat := (root q ε)⁻¹ • scalarExtension ℂ (T q ε)

theorem root_sq (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1) :
    root q ε ^ 2 = (scalar q ε : ℂ) := by
  have hc : 0 ≤ (scalar q ε : ℝ) := by
    exact_mod_cast (le_of_lt (interchange_scalar_positive q ε hq hε))
  unfold root
  exact_mod_cast Real.sq_sqrt hc

theorem root_ne_zero (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1) :
    root q ε ≠ 0 := by
  have hc : (scalar q ε : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (interchange_scalar_positive q ε hq hε))
  intro h
  have hs := root_sq q ε hq hε
  rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
  exact hc hs.symm

theorem trace_A_T (q ε : ℚ) (hq : q + 1 ≠ 0) :
    (A q * T q ε).trace = scalar q ε := by
  have ht : (A q).trace = q - 1 := by norm_num [Matrix.trace_fin_two, A] <;> ring
  calc
    (A q * T q ε).trace = (A q * A q).trace + (A q * B q ε).trace -
        (q - 1) * (A q).trace := by
      simp only [T, mul_sub, mul_add, mul_smul_comm, mul_one,
        Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    _ = scalar q ε := by
      rw [A_quadratic, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        AB_trace q ε hq, ht]
      norm_num [Matrix.trace_fin_two, scalar] <;> ring

theorem normalized_square (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1) :
    normalized q ε * normalized q ε = 1 := by
  have hd : q + 1 ≠ 0 := by linarith
  have hs : scalarExtension ℂ (T q ε) * scalarExtension ℂ (T q ε) =
      (scalar q ε : ℂ) • (1 : CMat) := by
    rw [show (scalar q ε : ℂ) • (1 : CMat) = scalar q ε • (1 : CMat) from
      Rat.cast_smul_eq_qsmul ℂ (scalar q ε) (1 : CMat)]
    simpa [scalar] using congrArg (scalarExtension ℂ) (interchange_square q ε hd)
  have hn := root_ne_zero q ε hq hε
  have hc : (root q ε)⁻¹ * ((root q ε)⁻¹ * (scalar q ε : ℂ)) = 1 := by
    rw [← root_sq q ε hq hε]
    field_simp [hn] <;> ring
  simp only [normalized, smul_mul_assoc, mul_smul_comm, hs, smul_smul, hc, one_smul]

theorem normalized_left (q ε : ℚ) :
    normalized q ε * scalarExtension ℂ (A q) =
      scalarExtension ℂ (B q ε) * normalized q ε := by
  have h := congrArg (scalarExtension ℂ) (interchange_left q ε)
  simp only [map_mul] at h
  simpa only [normalized, smul_mul_assoc, mul_smul_comm] using
    congrArg (fun M => (root q ε)⁻¹ • M) h

theorem normalized_right (q ε : ℚ) :
    normalized q ε * scalarExtension ℂ (B q ε) =
      scalarExtension ℂ (A q) * normalized q ε := by
  have h := congrArg (scalarExtension ℂ) (interchange_right q ε)
  simp only [map_mul] at h
  simpa only [normalized, smul_mul_assoc, mul_smul_comm] using
    congrArg (fun M => (root q ε)⁻¹ • M) h

theorem trace_A_normalized (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1) :
    (scalarExtension ℂ (A q) * normalized q ε).trace = root q ε := by
  have hd : q + 1 ≠ 0 := by linarith
  have ht : (scalarExtension ℂ (A q) * scalarExtension ℂ (T q ε)).trace =
      (scalar q ε : ℂ) := by
    rw [← map_mul]
    change ((A q * T q ε).map (algebraMap ℚ ℂ)).trace = _
    rw [← AddMonoidHom.map_trace, trace_A_T q ε hd]
    rfl
  rw [normalized, mul_smul_comm, Matrix.trace_smul, ht, ← root_sq q ε hq hε]
  change (root q ε)⁻¹ * root q ε ^ 2 = root q ε
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (root_ne_zero q ε hq hε), one_mul]

theorem rational_matrix_fixed (σ : ℂ ≃+* ℂ) (M : Mat) :
    (scalarExtension ℂ M).map σ = scalarExtension ℂ M := by
  ext i j
  simp [Matrix.map_apply]

theorem root_ratio (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (σ : ℂ ≃+* ℂ) : root q ε / σ (root q ε) = σ (root q ε) / root q ε := by
  have hn := root_ne_zero q ε hq hε
  have hsn : σ (root q ε) ≠ 0 := by simpa using hn
  have hs : σ (root q ε) ^ 2 = root q ε ^ 2 := by
    simp only [← map_pow, root_sq q ε hq hε, map_ratCast]
  apply (div_eq_div_iff hsn hn).2
  simpa only [pow_two] using hs.symm

theorem normalized_twist (q ε : ℚ) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1)
    (σ : ℂ ≃+* ℂ) :
    (normalized q ε).map σ = (σ (root q ε) / root q ε) • normalized q ε := by
  rw [← root_ratio q ε hq hε σ]
  have hn := root_ne_zero q ε hq hε
  have hsn : σ (root q ε) ≠ 0 := by simpa using hn
  ext i j
  have hf := congrArg (fun M : CMat => M i j) (rational_matrix_fixed σ (T q ε))
  simp only [Matrix.map_apply] at hf
  simp only [normalized, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hf]
  have hc : (root q ε / σ (root q ε)) * (root q ε)⁻¹ = (σ (root q ε))⁻¹ := by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
  rw [← mul_assoc, hc, map_inv₀]

end Feit.G2PrincipalNormalizedInterchangeR26
