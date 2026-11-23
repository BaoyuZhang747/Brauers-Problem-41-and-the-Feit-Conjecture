import Feit.ConductorWidthCentralComponent

/-! Exact trace and central scalar formulas for the genuine full-group
representation on the original central projector image. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthCentralComponent
open Representation IsotypicStabilizerTraceR2 IsotypicCharacterProjectorR2

variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)

local instance : Fintype Z := Fintype.ofFinite Z

theorem trace_eq_projector_trace (η : Irr Z) (g : G) :
    (component ρ Z hZ η).character g =
      LinearMap.trace ℂ V ((ρ g).comp (projector ρ Z η)) := by
  let p : V →ₗ[ℂ] space ρ Z η := (projector ρ Z η).rangeRestrict
  let i : space ρ Z η →ₗ[ℂ] V := (space ρ Z η).subtype
  have hpi : p.comp i = 1 := by
    ext x
    exact congrArg Subtype.val (projection_inclusion ρ Z hZ η x)
  have he : i.comp (((component ρ Z hZ η) g).comp p) =
      (ρ g).comp (projector ρ Z η) := by ext x; rfl
  symm
  rw [← he, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi]
  rfl

theorem character_formula (η : Irr Z) (g : G) :
    (component ρ Z hZ η).character g = η 1 / (Nat.card Z : ℂ) *
      ∑ z : Z, η z⁻¹ * ρ.character (g * z) := by
  rw [trace_eq_projector_trace]
  unfold projector operator
  have hη : η.realization.representation.character = (η : Z → ℂ) := η.realization_character
  simp only [hη, LinearMap.comp_smul, map_smul, smul_eq_mul]
  congr 1
  change LinearMap.trace ℂ V (ρ g * ∑ z : Z, η z⁻¹ • ρ z) = _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← map_mul]
  rfl

theorem linear_character_formula (η : Irr Z) (hη : η.degree = 1) (g : G) :
    (component ρ Z hZ η).character g = (Nat.card Z : ℂ)⁻¹ *
      ∑ z : Z, η z⁻¹ * ρ.character (g * z) := by
  rw [character_formula, Irr.apply_one, hη, Nat.cast_one, one_div]

theorem central_scalar (η : Irr Z) (hη : η.degree = 1) (z : Z) :
    component ρ Z hZ η z.val = η z • (1 : Module.End ℂ (space ρ Z η)) := by
  ext v
  obtain ⟨w, hw⟩ := v.property
  change ρ z v.val = η z • v.val
  rw [← hw]
  exact LinearMap.congr_fun (GradedIsotypicTraceR2.subgroup_projector_scalar ρ Z η hη z) w

include hZ in
theorem finrank_space_eq_pairing (η : Irr Z) :
    (Module.finrank ℂ (space ρ Z η) : ℂ) =
      (η.degree : ℂ) * characterInnerProduct (η : Z → ℂ) (ρ.character ∘ Z.subtype) := by
  have ht := trace_eq_projector_trace ρ Z hZ η 1
  simp only [Representation.char_one, map_one, ← Module.End.mul_eq_comp, one_mul] at ht
  have hp := trace_operator η.realization.representation (ρ.comp Z.subtype)
  have hη : η.realization.representation.character = (η : Z → ℂ) := η.realization_character
  rw [hη, Irr.apply_one] at hp
  exact ht.trans hp

include hZ in
theorem linear_finrank_space_eq_pairing (η : Irr Z) (hη : η.degree = 1) :
    (Module.finrank ℂ (space ρ Z η) : ℂ) =
      characterInnerProduct (η : Z → ℂ) (ρ.character ∘ Z.subtype) := by
  rw [finrank_space_eq_pairing ρ Z hZ η, hη, Nat.cast_one, one_mul]

end Feit.ConductorWidthCentralComponent
