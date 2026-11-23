import Feit.SameRootCyclotomicLineR29

/-! Attach the prescribed complex root to the actual compatible local embedding.
The same unit supplies the complex value, coefficient-field power, and local power. -/
noncomputable section

namespace Feit.SameRootLocalFieldAttachmentR29

set_option Elab.async false

/-- Compatibility transports the power of the same chosen normalization root. -/
theorem exists_same_root
    {Kv Ω : Type*} [Field Kv] [Field Ω]
    [Algebra ℚ Kv] [Algebra ℚ Ω] [Algebra Kv Ω]
    (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
    (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
    (xi : K) (alpha : ℂ) (f m : ℕ) (hf : 0 < f) (hm : 0 < m)
    (halpha : alpha ^ f = (xi : ℂ)) (hxi : (xi : ℂ) ^ m = 1) :
    ∃ t : cyclotomicClosureˣ,
      ((t : cyclotomicClosure) : ℂ) = alpha ∧
      (((t : cyclotomicClosure) : ℂ) ^ f) ∈ K ∧
      (j (t : cyclotomicClosure)) ^ f = algebraMap Kv Ω (iK xi) := by
  obtain ⟨t, ht⟩ := SameRootCyclotomicLineR29.exists_same_root_unit
    alpha (xi : ℂ) f m hf hm halpha hxi
  have hpower : (((t : cyclotomicClosure) ^ f : cyclotomicClosure) : ℂ) =
      (xi : ℂ) := by
    rw [IntermediateField.coe_pow, ht, halpha]
  have hK : (((t : cyclotomicClosure) : ℂ) ^ f) ∈ K := by
    rw [ht, halpha]
    exact xi.property
  have hK' : (((t : cyclotomicClosure) ^ f : cyclotomicClosure) : ℂ) ∈ K := by
    rw [hpower]
    exact xi.property
  have hxi' : (⟨((t : cyclotomicClosure) ^ f : cyclotomicClosure), hK'⟩ : K) = xi :=
    Subtype.ext hpower
  refine ⟨t, ht, hK, ?_⟩
  rw [← map_pow, hcompat ((t : cyclotomicClosure) ^ f) hK', hxi']

#check exists_same_root

end Feit.SameRootLocalFieldAttachmentR29
