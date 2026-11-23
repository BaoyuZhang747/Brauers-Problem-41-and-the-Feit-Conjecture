import Feit.ConductorWidthActionOrbit
import Feit.ConductorWidthCyclicRank

/-! # The necessary orbit condition for actual cyclic power families -/
noncomputable section
namespace Feit.ConductorWidth

section Family
variable {F : IntermediateField ℚ ℂ} {V J : Type*} [AddCommGroup V]

theorem galois_family_orbit_eq_range_orbit
    (h : Multiplicative V →* (F ≃ₐ[ℚ] F)) (x : J → F) :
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
    change (fun j => h v (x j)) = y
    rw [hv]
    exact hσ

variable [FiniteDimensional ℚ F] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]
local instance finiteBinaryFamilySpace : Finite V := Module.finite_of_finite Code.F₂

theorem galois_family_stabilizer_rank_le_finrank
    (h : Multiplicative V →* (F ≃ₐ[ℚ] F)) (x : J → F) :
    letI := galoisAddAction h
    Group.rank ↥(h.range ⊓ MulAction.stabilizer (F ≃ₐ[ℚ] F) x) ≤
      Module.finrank Code.F₂ (Code.pointStabilizer (V := V) x) := by
  letI := galoisAddAction h
  let K := Code.pointStabilizer (V := V) x
  let H := h.range ⊓ MulAction.stabilizer (F ≃ₐ[ℚ] F) x
  let f : Multiplicative K →* H := {
    toFun := fun v => ⟨h (Multiplicative.ofAdd (v.toAdd : V)),
      ⟨⟨Multiplicative.ofAdd (v.toAdd : V), rfl⟩,
        (Code.mem_pointStabilizer x (v.toAdd : V)).mp v.toAdd.property⟩⟩
    map_one' := by
      apply Subtype.ext
      exact h.map_one
    map_mul' := by
      intro v w
      apply Subtype.ext
      exact h.map_mul (Multiplicative.ofAdd (v.toAdd : V))
        (Multiplicative.ofAdd (w.toAdd : V)) }
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨v, hv⟩ := y.property.1
    have hk : v.toAdd ∈ K := by
      change (fun j => h v (x j)) = x
      rw [hv]
      exact y.property.2
    refine ⟨Multiplicative.ofAdd ⟨v.toAdd, hk⟩, ?_⟩
    apply Subtype.ext
    exact hv
  exact (Group.rank_le_of_surjective f hsurj).trans (Code.group_rank_le_finrank K)

end Family
end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
variable {V : Type*} [AddCommGroup V] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]

theorem cyclic_orbit_card_le_two_of_cyclicWidth_eq_finrank
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : cyclicWidth χ.character = Module.finrank Code.F₂ V) (g : G) :
    letI := galoisAddAction h
    Nat.card (AddAction.orbit V
      (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))) ≤ 2 := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := galoisAddAction h
  apply (Code.orbit_card_le_two_iff
    (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))).mpr
  rw [← hwidth]
  have hw := cyclicWidth_le_stabilizer_rank_add_one χ h.range hcontains g
  have hr := galois_family_stabilizer_rank_le_finrank h
    (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))
  exact hw.trans (Nat.add_le_add_right hr 1)

theorem range_cyclic_orbit_card_le_two_of_cyclicWidth_eq_finrank
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : cyclicWidth χ.character = Module.finrank Code.F₂ V) (g : G) :
    Nat.card (MulAction.orbit h.range
      (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))) ≤ 2 := by
  letI := galoisAddAction h
  have hχ := cyclic_orbit_card_le_two_of_cyclicWidth_eq_finrank χ h hcontains hwidth g
  rw [galois_family_orbit_eq_range_orbit h] at hχ
  exact hχ

theorem range_power_stabilizer_index_le_two_of_cyclicWidth_eq_finrank
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : cyclicWidth χ.character = Module.finrank Code.F₂ V) (g : G) :
    (MulAction.stabilizer h.range
      (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))).index ≤ 2 := by
  have hχ := range_cyclic_orbit_card_le_two_of_cyclicWidth_eq_finrank
    χ h hcontains hwidth g
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq]
  exact hχ

end Feit.ConductorWidthTrace
