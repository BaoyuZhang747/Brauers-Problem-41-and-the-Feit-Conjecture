import Feit.ConductorWidthRank
import Feit.ConductorWidthCodeOrbit
import Feit.ConductorWidthCodeRank

/-! # Necessity of the orbit condition on actual character values

The binary group acts through its specified homomorphism into the original
character-field automorphism group. The map from its point stabilizer onto
the image stabilizer is proved surjective; injectivity is not required.
-/

noncomputable section
namespace Feit.ConductorWidth

def galoisAddAction {F : IntermediateField ℚ ℂ} {V : Type*} [AddCommGroup V]
    (h : Multiplicative V →* (F ≃ₐ[ℚ] F)) : AddAction V F where
  vadd v x := h (Multiplicative.ofAdd v) x
  zero_vadd x := by
    change h 1 x = x
    simp
  add_vadd v w x := by
    change h (Multiplicative.ofAdd v * Multiplicative.ofAdd w) x =
      h (Multiplicative.ofAdd v) (h (Multiplicative.ofAdd w) x)
    rw [map_mul]
    rfl

section Rank
variable {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
variable {V : Type*} [AddCommGroup V] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]

local instance finiteBinaryActionSpace : Finite V := Module.finite_of_finite Code.F₂

theorem galois_stabilizer_rank_le_finrank
    (h : Multiplicative V →* (F ≃ₐ[ℚ] F)) (x : F) :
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
      change h v x = x
      rw [hv]
      exact y.property.2
    refine ⟨Multiplicative.ofAdd ⟨v.toAdd, hk⟩, ?_⟩
    apply Subtype.ext
    exact hv
  exact (Group.rank_le_of_surjective f hsurj).trans (Code.group_rank_le_finrank K)

end Rank
end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
variable {V : Type*} [AddCommGroup V] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]

theorem orbit_card_le_two_of_width_eq_finrank
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : width χ.character = Module.finrank Code.F₂ V) (g : G) :
    letI := galoisAddAction h
    Nat.card (AddAction.orbit V (ConductorWidthGalois.value χ g)) ≤ 2 := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := galoisAddAction h
  apply (Code.orbit_card_le_two_iff (ConductorWidthGalois.value χ g)).mpr
  rw [← hwidth]
  have hw := width_le_stabilizer_rank_add_one χ h.range hcontains g
  have hr := galois_stabilizer_rank_le_finrank h (ConductorWidthGalois.value χ g)
  exact hw.trans (Nat.add_le_add_right hr 1)

end Feit.ConductorWidthTrace
