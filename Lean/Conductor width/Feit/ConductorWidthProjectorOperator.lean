import Feit.IsotypicStabilizerTraceR2

/-! A prescribed operator inverting the central subgroup restricts to its
self-inverse character component. Its literal trace is the projector average. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthProjectorOperator
open Representation IsotypicStabilizerTraceR2 IsotypicCharacterProjectorR2

variable {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (Z : Subgroup G) (η : Irr Z)
    (T : Module.End ℂ V)
    (hT : ∀ z : Z, T * ρ z.val = ρ z⁻¹.val * T)
    (hη : ∀ z : Z, η z⁻¹ = η z)

local instance projectorOperatorFintype : Fintype Z := Fintype.ofFinite Z

include hT hη
theorem commutes_projector : T.comp (projector ρ Z η) = (projector ρ Z η).comp T := by
  have hchar : η.realization.representation.character = (η : Z → ℂ) := η.realization_character
  unfold projector operator
  simp only [hchar, LinearMap.comp_smul, LinearMap.smul_comp]
  congr 1
  simp only [← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, MonoidHom.comp_apply]
  refine Fintype.sum_equiv (Equiv.inv Z) _ _ ?_
  intro z
  simp only [Equiv.inv_apply, inv_inv, Subgroup.subtype_apply]
  rw [hT, hη]

theorem space_stable : space ρ Z η ≤ (space ρ Z η).comap T := by
  rintro v ⟨w, rfl⟩
  refine ⟨T w, ?_⟩
  exact (LinearMap.congr_fun (commutes_projector ρ Z η T hT hη) w).symm

def restricted : Module.End ℂ (space ρ Z η) where
  toFun v := ⟨T v.val, space_stable ρ Z η T hT hη v.property⟩
  map_add' v w := Subtype.ext (T.map_add v.val w.val)
  map_smul' c v := Subtype.ext (T.map_smul c v.val)

theorem restricted_square (hs : ∀ v : space ρ Z η, T (T v.val) = v.val) :
    restricted ρ Z η T hT hη * restricted ρ Z η T hT hη = 1 := by
  ext v
  exact hs v

theorem restricted_trace : LinearMap.trace ℂ (space ρ Z η) (restricted ρ Z η T hT hη) =
    LinearMap.trace ℂ V (T.comp (projector ρ Z η)) := by
  let p : V →ₗ[ℂ] space ρ Z η := (projector ρ Z η).rangeRestrict
  let i : space ρ Z η →ₗ[ℂ] V := (space ρ Z η).subtype
  have hpi : p.comp i = 1 := by
    ext v
    obtain ⟨w, hw⟩ := v.property
    change projector ρ Z η v.val = v.val
    rw [← hw]
    exact LinearMap.congr_fun (projector_idempotent ρ Z η) w
  have he : i.comp ((restricted ρ Z η T hT hη).comp p) = T.comp (projector ρ Z η) := by
    ext v
    rfl
  rw [← he, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi]
  rfl

theorem restricted_trace_formula :
    LinearMap.trace ℂ (space ρ Z η) (restricted ρ Z η T hT hη) =
      η 1 / (Nat.card Z : ℂ) * ∑ z : Z, η z⁻¹ * LinearMap.trace ℂ V (T * ρ z.val) := by
  rw [restricted_trace ρ Z η T hT hη]
  have hchar : η.realization.representation.character = (η : Z → ℂ) := η.realization_character
  unfold projector operator
  simp only [hchar, LinearMap.comp_smul, map_smul, smul_eq_mul]
  congr 1
  change LinearMap.trace ℂ V (T * ∑ z : Z, η z⁻¹ • ρ z.val) = _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_smul_comm, map_smul, smul_eq_mul]

end Feit.ConductorWidthProjectorOperator
