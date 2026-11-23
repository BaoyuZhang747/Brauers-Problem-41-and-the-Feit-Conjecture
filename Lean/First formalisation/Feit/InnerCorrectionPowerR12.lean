import Feit.FiniteModelLangNormR11

/-! The inner correction in exceptional_common.tex:85--87. The ordered
power identity is first proved in a monoid, so it applies to actual scheme
endomorphisms as well as point maps. The group consequence uses only plain
endomorphisms; no inverse Frobenius or inner-twist model is assumed. -/
noncomputable section
namespace Feit.InnerCorrectionPowerR12
open LangNormCarrier

section Monoid
variable {X H : Type*} [Group X] [Monoid H]
  (f : X →* X) (I : X →* H) (t : H)

theorem power_transport (ht : ∀ x, t * I x = I (f x) * t)
    (m : ℕ) (x : X) : t ^ m * I x = I (f^[m] x) * t ^ m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    calc
      t ^ (m + 1) * I x = t ^ m * (t * I x) := by
        rw [pow_succ, mul_assoc]
      _ = t ^ m * (I (f x) * t) := by rw [ht]
      _ = (t ^ m * I (f x)) * t := (mul_assoc _ _ _).symm
      _ = (I (f^[m] (f x)) * t ^ m) * t := by rw [ih]
      _ = I (f^[m+1] x) * t ^ (m+1) := by
        rw [Function.iterate_succ_apply, pow_succ, mul_assoc]

theorem corrected_power (ht : ∀ x, t * I x = I (f x) * t)
    (b : X) (m : ℕ) :
    (I b * t) ^ m = I (twistedProduct f b m) * t ^ m := by
  induction m with
  | zero => simp [twistedProduct]
  | succ m ih =>
    rw [pow_succ, ih, twistedProduct, map_mul, pow_succ]
    calc
      (I (twistedProduct f b m) * t ^ m) * (I b * t) =
          I (twistedProduct f b m) * (t ^ m * I b) * t := by
        simp only [mul_assoc]
      _ = I (twistedProduct f b m) * (I (f^[m] b) * t ^ m) * t := by
        rw [power_transport f I t ht]
      _ = (I (twistedProduct f b m) * I (f^[m] b)) * (t ^ m * t) := by
        simp only [mul_assoc]
end Monoid

section Group
variable {X : Type*} [Group X]

def corrected (f : X →* X) (b : X) : X →* X :=
  (MulAut.conj b).toMonoidHom.comp f

theorem corrected_iterate (f : X →* X) (b : X) (m : ℕ) (x : X) :
    (corrected f b)^[m] x =
      twistedProduct f b m * f^[m] x * (twistedProduct f b m)⁻¹ := by
  induction m generalizing x with
  | zero => simp [twistedProduct]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change twistedProduct f b m * f^[m] (b * f x * b⁻¹) *
      (twistedProduct f b m)⁻¹ = _
    rw [iterate_map_mul, iterate_map_mul, iterate_map_inv,
      twistedProduct, Function.iterate_succ_apply]
    group

theorem correction_return (f F : X →* X) (y b : X) (m : ℕ)
    (hreturn : ∀ x, f^[m] x = y * F x * y⁻¹)
    (hnorm : twistedProduct f b m = y⁻¹) :
    (∀ x, (corrected f b)^[m] x = F x) ∧
      Function.Commute (corrected f b) F := by
  have hp (x : X) : (corrected f b)^[m] x = F x := by
    rw [corrected_iterate, hnorm, hreturn]
    group
  refine ⟨hp, ?_⟩
  intro x
  rw [← hp x, ← hp (corrected f b x)]
  exact (Function.iterate_succ_apply' (corrected f b) m x).symm.trans
    (Function.iterate_succ_apply (corrected f b) m x)

theorem exists_correction (f F : X →* X) (y : X) (m : ℕ)
    (hreturn : ∀ x, f^[m] x = y * F x * y⁻¹)
    (hLang : Function.Surjective (fun a : X => a⁻¹ * f^[m] a)) :
    ∃ b : X, twistedProduct f b m = y⁻¹ ∧
      (∀ x, (corrected f b)^[m] x = F x) ∧
      Function.Commute (corrected f b) F := by
  obtain ⟨b, hb⟩ := FiniteModelLangNormR11.norm_surjective f m hLang y⁻¹
  exact ⟨b, hb, correction_return f F y b m hreturn hb⟩
end Group
end Feit.InnerCorrectionPowerR12
