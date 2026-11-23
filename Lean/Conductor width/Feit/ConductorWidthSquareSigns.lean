import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Actual Galois signs of elements with rational square

These are characters of the actual Galois group of the ambient field. Their
independence follows from Dedekind independence, not an assumed sign model.
-/

noncomputable section
namespace Feit.ConductorWidthSquareSigns

variable {E : Type*} [Field E] [Algebra ℚ E]

theorem apply_eq_or_eq_neg {a : E}
    (hsq : a ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (σ : E ≃ₐ[ℚ] E) :
    σ a = a ∨ σ a = -a := by
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hsq
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, ← hr, σ.commutes]

theorem ratio_eq_one_or_neg_one {a : E} (ha : a ≠ 0)
    (hsq : a ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (σ : E ≃ₐ[ℚ] E) :
    σ a / a = 1 ∨ σ a / a = -1 := by
  rcases apply_eq_or_eq_neg hsq σ with h | h
  · exact Or.inl (by rw [h, div_self ha])
  · exact Or.inr (by rw [h, neg_div, div_self ha])

/-- The literal sign of an element under an automorphism. -/
def sign (a : E) (ha : a ≠ 0) (hsq : a ^ 2 ∈ (⊥ : IntermediateField ℚ E)) :
    (E ≃ₐ[ℚ] E) →* E where
  toFun σ := σ a / a
  map_one' := by simp [ha]
  map_mul' σ τ := by
    have hfix : σ (τ a / a) = τ a / a := by
      rcases ratio_eq_one_or_neg_one ha hsq τ with h | h <;> rw [h] <;> simp
    change σ (τ a) / a = (σ a / a) * (τ a / a)
    rw [← hfix, map_div₀]
    have hσ : σ a ≠ 0 := by simpa only [map_zero] using σ.injective.ne ha
    field_simp [ha, hσ] <;> ring

@[simp] theorem sign_apply (a : E) (ha : a ≠ 0)
    (hsq : a ^ 2 ∈ (⊥ : IntermediateField ℚ E)) (σ : E ≃ₐ[ℚ] E) :
    sign a ha hsq σ = σ a / a := rfl

variable [FiniteDimensional ℚ E] [IsGalois ℚ E]

/-- Two actual signs coincide precisely when the quotient of the elements
is rational. -/
theorem sign_eq_iff {a b : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsa : a ^ 2 ∈ (⊥ : IntermediateField ℚ E))
    (hsb : b ^ 2 ∈ (⊥ : IntermediateField ℚ E)) :
    sign a ha hsa = sign b hb hsb ↔ a / b ∈ (⊥ : IntermediateField ℚ E) := by
  rw [IsGalois.mem_bot_iff_fixed]
  constructor
  · intro h σ
    have hh := DFunLike.congr_fun h σ
    change σ a / a = σ b / b at hh
    have hσb : σ b ≠ 0 := by simpa only [map_zero] using σ.injective.ne hb
    rw [map_div₀]
    apply (div_eq_div_iff hσb hb).mpr
    simpa only [mul_comm] using (div_eq_div_iff ha hb).mp hh
  · intro h
    apply MonoidHom.ext
    intro σ
    change σ a / a = σ b / b
    apply (div_eq_div_iff ha hb).mpr
    have hh := h σ
    have hσb : σ b ≠ 0 := by simpa only [map_zero] using σ.injective.ne hb
    rw [map_div₀] at hh
    simpa only [mul_comm] using (div_eq_div_iff hσb hb).mp hh

/-- Distinct actual square signs give rationally independent elements. -/
theorem linearIndependent_of_sign_injective {I : Type*} (a : I → E)
    (ha : ∀ i, a i ≠ 0) (hsq : ∀ i, a i ^ 2 ∈ (⊥ : IntermediateField ℚ E))
    (hinj : Function.Injective (fun i => sign (a i) (ha i) (hsq i))) :
    LinearIndependent ℚ a := by
  classical
  have hsign : LinearIndependent E
      (fun i => (sign (a i) (ha i) (hsq i) : (E ≃ₐ[ℚ] E) → E)) :=
    (linearIndependent_monoidHom (E ≃ₐ[ℚ] E) E).comp _ hinj
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  have hz : ∑ j ∈ s, (algebraMap ℚ E (c j) * a j) •
      (sign (a j) (ha j) (hsq j) : (E ≃ₐ[ℚ] E) → E) = 0 := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sign_apply]
    calc
      _ = ∑ j ∈ s, algebraMap ℚ E (c j) * σ (a j) := by
        apply Finset.sum_congr rfl
        intro j hj
        field_simp [ha j] <;> ring
      _ = σ (∑ j ∈ s, c j • a j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Algebra.smul_def, map_mul, σ.commutes]
      _ = 0 := by rw [hc, map_zero]
  have hzero := (linearIndependent_iff'.mp hsign) s
    (fun j => algebraMap ℚ E (c j) * a j) hz i hi
  apply (algebraMap ℚ E).injective
  simpa only [map_zero] using ((mul_eq_zero.mp hzero).resolve_right (ha i))

theorem linearIndependent_of_ratios_not_rational {I : Type*} (a : I → E)
    (ha : ∀ i, a i ≠ 0) (hsq : ∀ i, a i ^ 2 ∈ (⊥ : IntermediateField ℚ E))
    (hneq : ∀ i j, i ≠ j → a i / a j ∉ (⊥ : IntermediateField ℚ E)) :
    LinearIndependent ℚ a := by
  apply linearIndependent_of_sign_injective a ha hsq
  intro i j h
  by_contra hij
  exact hneq i j hij ((sign_eq_iff (ha i) (ha j) (hsq i) (hsq j)).mp h)

end Feit.ConductorWidthSquareSigns
