import Feit.ScalarCosetStabilizerR3

/-! Actual coefficient transport of a complex root coset. This proves the
scalar-support part of the uniform packet calculation; identification with
an irreducible character packet remains a separate obligation. -/

noncomputable section
namespace Feit.ScalarCosetCoefficientR3
open ScalarCosetStabilizerR3

theorem map_mem_roots (f : MulAut ℂˣ) (k : ℕ) (x : ℂˣ) :
    f x ∈ rootsOfUnity k ℂ ↔ x ∈ rootsOfUnity k ℂ := by
  simp only [mem_rootsOfUnity, ← map_pow]
  constructor
  · intro h
    apply f.injective
    simpa using h
  · intro h
    rw [h,map_one]

theorem image_rootSupport (f : MulAut ℂˣ) (k : ℕ) (lam : ℂˣ) :
    f '' rootSupport k lam = rootSupport k (f lam) := by
  ext x
  obtain ⟨y,rfl⟩ := f.surjective x
  have heq : f y ∈ rootSupport k (f lam) ↔ y ∈ rootSupport k lam := by
    change (f lam)⁻¹*f y ∈ rootsOfUnity k ℂ ↔ lam⁻¹*y ∈ rootsOfUnity k ℂ
    rw [← map_inv, ← map_mul, map_mem_roots]
  rw [heq]
  constructor
  · rintro ⟨z,hz,hzy⟩
    exact f.injective hzy ▸ hz
  · intro hy
    exact ⟨y,hy,rfl⟩

theorem scalar_translate_image_iff (f : MulAut ℂˣ) (k Q : ℕ) (lam : ℂˣ) :
    (∃ c : rootsOfUnity Q ℂ,
      rootSupport k (c.val*lam) = f '' rootSupport k lam) ↔
      lam⁻¹*f lam ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ := by
  rw [image_rootSupport]
  exact translate_exists_iff _ _ _ _

theorem scalar_translate_image_power_iff (f : MulAut ℂˣ) (k Q : ℕ) (lam : ℂˣ)
    (u : ℤ) (hu : f lam = lam^u) :
    (∃ c : rootsOfUnity Q ℂ,
      rootSupport k (c.val*lam) = f '' rootSupport k lam) ↔
      lam^(u-1) ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ := by
  rw [scalar_translate_image_iff, hu]
  have heq : lam⁻¹*lam^u=lam^(u-1) := by
    rw [zpow_sub, zpow_one]
    simp [mul_comm]
  rw [heq]

/-- Literal transport by an actual rational coefficient automorphism. -/
def coefficient (sigma : ℂ ≃ₐ[ℚ] ℂ) : MulAut ℂˣ :=
  Units.mapEquiv sigma.toMulEquiv

@[simp] theorem coefficient_value (sigma : ℂ ≃ₐ[ℚ] ℂ) (x : ℂˣ) :
    (coefficient sigma x : ℂ) = sigma (x : ℂ) := rfl

theorem coefficient_packet_iff (sigma : ℂ ≃ₐ[ℚ] ℂ) (k Q : ℕ) (lam : ℂˣ) :
    (∃ c : rootsOfUnity Q ℂ,
      rootSupport k (c.val*lam) = coefficient sigma '' rootSupport k lam) ↔
      lam⁻¹*coefficient sigma lam ∈ rootsOfUnity k ℂ ⊔ rootsOfUnity Q ℂ :=
  scalar_translate_image_iff (coefficient sigma) k Q lam

end Feit.ScalarCosetCoefficientR3
