import Feit.LangNormCarrier
import Feit.CyclicAutomorphismRepresentationR14

/-! The actual corrected Lang element in exc:e7-diagonal-pair.
The same x with x^-1 F^m(x)=z yields t=x F(x)^-1. Its correction t*z
has norm one because m is odd and z is central of order dividing two.
The same correction supplies the diagonal/field covariance; no corrected
norm or covariance conclusion is an input. F remains an endomorphism. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7DiagonalLangNormR44
open LangNormCarrier CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (F : X →* X)

/-- Ordered norms commute with a fixed central factor. -/
theorem twistedProduct_mul_central (t z : X) (hz : z ∈ Subgroup.center X)
    (hFz : F z = z) (n : ℕ) :
    twistedProduct F (t * z) n = twistedProduct F t n * z ^ n := by
  induction n with
  | zero => simp [twistedProduct]
  | succ n ih =>
    rw [twistedProduct, ih, iterate_map_mul,
      Function.IsFixedPt.iterate hFz n, twistedProduct, pow_succ]
    have hc : z ^ n * F^[n] t = F^[n] t * z ^ n :=
      (Subgroup.mem_center_iff.mp ((Subgroup.center X).pow_mem hz n) (F^[n] t)).symm
    calc
      twistedProduct F t n * z ^ n * (F^[n] t * z) =
          twistedProduct F t n * (z ^ n * F^[n] t) * z := by simp [mul_assoc]
      _ = (twistedProduct F t n * F^[n] t) * (z ^ n * z) := by rw [hc]; simp [mul_assoc]

variable (m : ℕ) (hm : Odd m) (x z : X)
    (hz : z ∈ Subgroup.center X) (hz2 : z ^ 2 = 1)
    (hFz : F z = z) (hLang : x⁻¹ * F^[m] x = z)

include hz2 in
theorem inverse_center : z⁻¹ = z := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using hz2

include hz2 hFz hLang in
theorem lift_fixed : F^[m] (LangNormCarrier.lift F x) = LangNormCarrier.lift F x := by
  apply LangNormCarrier.lift_fixed F m x z
  · simpa only [inverse_center z hz2] using hLang
  · exact hFz

include hz hz2 hLang in
theorem lift_norm : twistedProduct F (LangNormCarrier.lift F x) m = z := by
  apply LangNormCarrier.norm_lift_of_commute F m x z
  · simpa only [inverse_center z hz2] using hLang
  · exact Subgroup.mem_center_iff.mp hz x

include hm hz hz2 hFz hLang in
theorem corrected_norm : twistedProduct F (LangNormCarrier.lift F x * z) m = 1 := by
  rw [twistedProduct_mul_central F _ z hz hFz m, lift_norm F m x z hz hz2 hLang]
  obtain ⟨k, hk⟩ := hm
  rw [hk]
  simp [pow_add, pow_mul, hz2, ← pow_two]

include hz in
theorem corrected_conjugation (y : X) :
    (LangNormCarrier.lift F x * z) * F (x * y * x⁻¹) *
        (LangNormCarrier.lift F x * z)⁻¹ = x * F y * x⁻¹ := by
  let a := LangNormCarrier.lift F x
  have hc : z * F (x * y * x⁻¹) * z⁻¹ = F (x * y * x⁻¹) := by
    rw [(Subgroup.mem_center_iff.mp hz (F (x * y * x⁻¹))).symm]
    simp [mul_assoc]
  calc
    (a * z) * F (x * y * x⁻¹) * (a * z)⁻¹ =
        a * (z * F (x * y * x⁻¹) * z⁻¹) * a⁻¹ := by simp [mul_inv_rev, mul_assoc]
    _ = a * F (x * y * x⁻¹) * a⁻¹ := by rw [hc]
    _ = x * F y * x⁻¹ := by simp [a, LangNormCarrier.lift, map_mul, map_inv, mul_inv_rev, mul_assoc]

/-- Literal original finite fixed-point embedding; the corrected element
is selected from the same Lang witness, with both required relations. -/
theorem exists_original_corrected
    {N : Type*} [Group N] (i : N →* X) (hi : Function.Injective i)
    (b delta : MulAut N) (zN : N) (hzN : i zN = z)
    (hb : ∀ n, i (b n) = F (i n))
    (hdelta : ∀ n, i (delta n) = x * i n * x⁻¹)
    (hfixed : ∀ y : X, F^[m] y = y → ∃ n : N, i n = y)
    (hz : z ∈ Subgroup.center X) (hz2 : z ^ 2 = 1)
    (hFz : F z = z) (hLang : x⁻¹ * F^[m] x = z) (hm : Odd m) :
    ∃ t : N, i t = LangNormCarrier.lift F x ∧
      twistedProduct F (i (t * zN)) m = 1 ∧
      (∀ n : N, delta (b n) = (t * zN) * b (delta n) * (t * zN)⁻¹) := by
  obtain ⟨t, ht⟩ := hfixed _ (lift_fixed F m x z hz2 hFz hLang)
  refine ⟨t, ht, ?_, ?_⟩
  · rw [map_mul, ht, hzN]
    exact corrected_norm F m hm x z hz hz2 hFz hLang
  · intro n
    apply hi
    rw [hdelta, hb, map_mul, map_mul, map_inv, hb, hdelta, map_mul, ht, hzN]
    exact (corrected_conjugation F x z hz (i n)).symm

end Feit.E7DiagonalLangNormR44
