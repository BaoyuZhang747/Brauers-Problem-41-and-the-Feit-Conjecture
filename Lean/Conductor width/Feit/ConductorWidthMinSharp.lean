import Feit.ConductorWidthMain
import Feit.ConductorWidthMinimum

/-! The exact first prime count at which width greater than r occurs. -/
noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidth

theorem primitive_minimal_prime_count (r : ℕ) :
    ∃ (G : Type) (gG : Group G), letI := gG
      ∃ (fG : Finite G), letI := fG
      ∃ χ : OrdinaryIrreducibleCharacter G,
        χ.IsPrimitive ∧ Function.Injective χ.representation ∧
        Odd (characterConductor χ.character) ∧ Squarefree (characterConductor χ.character) ∧
        (characterConductor χ.character).primeFactors.card = 2 ^ (r + 1) - 1 ∧
        cyclicWidth χ.character = r + 1 ∧ width χ.character = r + 1 ∧
        fieldWidth χ.character = r + 1 ∧
        Feit.ConductorWidthTrace.galoisGeneratorNumber χ = r + 1 := by
  have hpow : 1 < 2 ^ (r + 1) := one_lt_pow₀ (by decide) (by omega)
  have ht : 0 < 2 ^ (r + 1) - 1 := by omega
  have hlog : Nat.log2 (2 ^ (r + 1) - 1 + 1) = r + 1 := by
    rw [Nat.sub_add_cancel (by omega), Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  obtain ⟨G, gG, h⟩ := primitive_sharpness (2 ^ (r + 1) - 1) ht
  letI := gG
  obtain ⟨fG, h⟩ := h
  letI := fG
  obtain ⟨χ, hχ⟩ := h
  refine ⟨G, gG, fG, χ, ?_⟩
  simpa only [hlog] using hχ

end Feit.ConductorWidthUnitary
