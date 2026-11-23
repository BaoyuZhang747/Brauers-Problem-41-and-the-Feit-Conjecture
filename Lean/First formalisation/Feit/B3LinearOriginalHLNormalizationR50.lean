import Feit.B3LinearOriginalHLBridgeR46
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Numeric specialization of Howlett--Lehrer 4.3(i)--(ii) on the original
complement r and simple reflections. The source equations use the positive
square-root coefficients and the actual indices q^6,q,q^7, with trivial cocycle.
J=q^6 B_r is the manuscript operator, distinct from source-normalized T_r.
The original representatives/complement membership/index dictionary and the
normalized A2 braid application of HL4.7 remain precise cited inputs. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalHLNormalizationR50

variable (q : ℝ) (hq : 0<q)

include hq in
theorem complement_square_coefficient :
    Real.sqrt ((q^6)⁻¹*(q^6)⁻¹)=(q^6)⁻¹ := by
  rw [←pow_two,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hq 6))]

include hq in
theorem complement_cross_coefficient :
    Real.sqrt ((q^6)⁻¹*q⁻¹*q^7)=1 := by
  have hi : (q^6)⁻¹*q⁻¹*q^7=1 := by
    field_simp [hq.ne']
  rw [hi,Real.sqrt_one]

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (Br : A)
  (hBr : Br*Br=(Real.sqrt ((q^6)⁻¹*(q^6)⁻¹) : ℂ) • (1:A))

include hq hBr in
theorem original_J_square : (((q:ℂ)^6) • Br)^2=(q:ℂ)^6 • (1:A) := by
  have hqC : (q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hs : Br*Br=((q:ℂ)^6)⁻¹ • (1:A) := by
    rw [hBr,complement_square_coefficient q hq]
    simp only [Complex.ofReal_inv,Complex.ofReal_pow]
  rw [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,hs,smul_smul]
  congr 1
  simp [mul_assoc,hqC]

variable (B1 B2 C1 C2 : A) (epsilon0 : ℂ)
  (hBr1 : Br*B1=(Real.sqrt ((q^6)⁻¹*q⁻¹*q^7):ℂ) • C1)
  (h2Br : B2*Br=(Real.sqrt ((q^6)⁻¹*q⁻¹*q^7):ℂ) • C1)
  (hBr2 : Br*B2=(Real.sqrt ((q^6)⁻¹*q⁻¹*q^7):ℂ) • C2)
  (h1Br : B1*Br=(Real.sqrt ((q^6)⁻¹*q⁻¹*q^7):ℂ) • C2)

include hBr1 h2Br hBr2 h1Br in
theorem original_J_interchanges :
    (((q:ℂ)^6) • Br)*((epsilon0*(q:ℂ)) • B1)=
      ((epsilon0*(q:ℂ)) • B2)*(((q:ℂ)^6) • Br) ∧
    (((q:ℂ)^6) • Br)*((epsilon0*(q:ℂ)) • B2)=
      ((epsilon0*(q:ℂ)) • B1)*(((q:ℂ)^6) • Br) := by
  have ha : Br*B1=B2*Br := hBr1.trans h2Br.symm
  have hb : Br*B2=B1*Br := hBr2.trans h1Br.symm
  constructor
  · simp only [smul_mul_assoc,mul_smul_comm,smul_smul,ha]
    congr 1
    ring
  · simp only [smul_mul_assoc,mul_smul_comm,smul_smul,hb]
    congr 1
    ring

set_option pp.maxSteps 20000 in
#check original_J_square
set_option pp.maxSteps 20000 in
#check original_J_interchanges
end Feit.B3LinearOriginalHLNormalizationR50
