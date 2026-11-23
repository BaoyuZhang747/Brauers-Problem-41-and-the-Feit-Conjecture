import Feit.ConductorWidthAction

/-! # The pulled-back binary action has the original image orbits -/
noncomputable section
namespace Feit.ConductorWidth

theorem galois_orbit_eq_range_orbit {F : IntermediateField ℚ ℂ}
    {V : Type*} [AddCommGroup V]
    (h : Multiplicative V →* (F ≃ₐ[ℚ] F)) (x : F) :
    letI := galoisAddAction h
    AddAction.orbit V x = MulAction.orbit h.range x := by
  letI := galoisAddAction h
  ext y
  rw [AddAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨⟨h (Multiplicative.ofAdd v), Multiplicative.ofAdd v, rfl⟩, hv⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨v, hv⟩ := σ.property
    refine ⟨v.toAdd, ?_⟩
    change h v x = y
    rw [hv]
    exact hσ

end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth

theorem range_orbit_card_le_two_of_width_eq_finrank
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
    {V : Type*} [AddCommGroup V] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : width χ.character = Module.finrank Code.F₂ V) (g : G) :
    Nat.card (MulAction.orbit h.range (ConductorWidthGalois.value χ g)) ≤ 2 := by
  letI := galoisAddAction h
  have hχ := orbit_card_le_two_of_width_eq_finrank χ h hcontains hwidth g
  rw [galois_orbit_eq_range_orbit h] at hχ
  exact hχ

end Feit.ConductorWidthTrace
