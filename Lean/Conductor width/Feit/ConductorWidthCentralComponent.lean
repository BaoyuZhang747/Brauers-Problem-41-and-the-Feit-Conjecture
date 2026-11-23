import Feit.GradedIsotypicTraceR2

/-! Genuine ambient representations on the explicit central character
projector images. Distinct linear central characters give orthogonal splits. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthCentralComponent
open Representation IsotypicStabilizerTraceR2

variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)

local instance : Fintype Z := Fintype.ofFinite Z

include hZ

theorem central_projector_commutes (η : Irr Z) (g : G) :
    (ρ g).comp (projector ρ Z η) = (projector ρ Z η).comp (ρ g) := by
  unfold projector IsotypicCharacterProjectorR2.operator
  simp only [LinearMap.comp_smul, LinearMap.smul_comp]
  congr 1
  simp only [← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, MonoidHom.comp_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Subgroup.subtype_apply]
  rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp (hZ z.property) g)]

theorem central_space_stable (η : Irr Z) (g : G) :
    space ρ Z η ≤ (space ρ Z η).comap (ρ g) := by
  rintro v ⟨w, rfl⟩
  refine ⟨ρ g w, ?_⟩
  exact (LinearMap.congr_fun (central_projector_commutes ρ Z hZ η g) w).symm

def component (η : Irr Z) : Representation ℂ G (space ρ Z η) :=
  Representation.subrepresentation ρ (space ρ Z η) (central_space_stable ρ Z hZ η)

def inclusion (η : Irr Z) : IntertwiningMap (component ρ Z hZ η) ρ where
  toLinearMap := (space ρ Z η).subtype
  isIntertwining' _ := rfl

def projection (η : Irr Z) : IntertwiningMap ρ (component ρ Z hZ η) where
  toLinearMap := (projector ρ Z η).rangeRestrict
  isIntertwining' g := by
    ext v
    exact (LinearMap.congr_fun (central_projector_commutes ρ Z hZ η g) v).symm

theorem projection_inclusion (η : Irr Z) (v : space ρ Z η) :
    projection ρ Z hZ η (inclusion ρ Z hZ η v) = v := by
  apply Subtype.ext
  obtain ⟨w, hw⟩ := v.property
  change projector ρ Z η v.val = v.val
  rw [← hw]
  exact LinearMap.congr_fun (projector_idempotent ρ Z η) w

theorem projector_orthogonal (η ψ : Irr Z) (hη : η.degree = 1) (hψ : ψ.degree = 1)
    (hne : η ≠ ψ) (v : V) : projector ρ Z η (projector ρ Z ψ v) = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : Z, η z ≠ ψ z := by
    by_contra! h
    exact hne (Irr.ext h)
  have hsη := LinearMap.congr_fun
    (GradedIsotypicTraceR2.subgroup_projector_scalar ρ Z η hη z) (projector ρ Z ψ v)
  have hsψ := LinearMap.congr_fun
    (GradedIsotypicTraceR2.subgroup_projector_scalar ρ Z ψ hψ z) v
  have hc := LinearMap.congr_fun (central_projector_commutes ρ Z hZ η z.val)
    (projector ρ Z ψ v)
  have he : η z • projector ρ Z η (projector ρ Z ψ v) =
      ψ z • projector ρ Z η (projector ρ Z ψ v) := by
    change ρ z (projector ρ Z η (projector ρ Z ψ v)) =
      η z • projector ρ Z η (projector ρ Z ψ v) at hsη
    change ρ z (projector ρ Z ψ v) = ψ z • projector ρ Z ψ v at hsψ
    change ρ z (projector ρ Z η (projector ρ Z ψ v)) =
      projector ρ Z η (ρ z (projector ρ Z ψ v)) at hc
    rw [hsψ, map_smul] at hc
    exact hsη.symm.trans hc
  have hh : (η z - ψ z) • projector ρ Z η (projector ρ Z ψ v) = 0 := by
    rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hz)

theorem projection_inclusion_other (η ψ : Irr Z) (hη : η.degree = 1) (hψ : ψ.degree = 1)
    (hne : η ≠ ψ) (v : space ρ Z ψ) :
    projection ρ Z hZ η (inclusion ρ Z hZ ψ v) = 0 := by
  apply Subtype.ext
  obtain ⟨w, hw⟩ := v.property
  change projector ρ Z η v.val = 0
  rw [← hw]
  exact projector_orthogonal ρ Z hZ η ψ hη hψ hne w

end Feit.ConductorWidthCentralComponent
