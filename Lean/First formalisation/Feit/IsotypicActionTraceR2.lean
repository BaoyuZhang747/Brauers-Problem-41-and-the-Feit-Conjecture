import Feit.IsotypicSubspaceTransportR2

/-! The weighted trace formula for any actual upper group action implementing
character-preserving automorphisms of the subgroup. This is the concrete
bridge from selector subspace restriction to coefficient-return traces. -/

noncomputable section
namespace Feit.IsotypicActionTraceR2

open IsotypicStabilizerTraceR2 IsotypicSubspaceTransportR2

variable {A H V : Type} [Group A] [Finite A] [Group H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance (U : Subgroup A) : Fintype U := Fintype.ofFinite U

theorem trace_eq_projector (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (R : Representation ℂ H V) (a : H →* MulAut U)
    (hη : ∀ (h : H) (u : U), η (a h u) = η u)
    (hR : ∀ (h : H) (u : U), R h * ρ u = ρ (a h u) * R h) (h : H) :
    (actionRepresentation ρ U η R a hη hR).character h =
      LinearMap.trace ℂ V ((R h).comp (projector ρ U η)) := by
  let p : V →ₗ[ℂ] space ρ U η := (projector ρ U η).rangeRestrict
  let i : space ρ U η →ₗ[ℂ] V := (space ρ U η).subtype
  have hpi : p.comp i = 1 := by
    ext x
    obtain ⟨v, hv⟩ := x.property
    change projector ρ U η x.val = x.val
    rw [← hv]
    exact LinearMap.congr_fun (projector_idempotent ρ U η) v
  have he : i.comp ((actionRepresentation ρ U η R a hη hR h).comp p) =
      (R h).comp (projector ρ U η) := by ext x; rfl
  symm
  rw [← he, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi]
  rfl

theorem character_formula (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (R : Representation ℂ H V) (a : H →* MulAut U)
    (hη : ∀ (h : H) (u : U), η (a h u) = η u)
    (hR : ∀ (h : H) (u : U), R h * ρ u = ρ (a h u) * R h) (h : H) :
    (actionRepresentation ρ U η R a hη hR).character h =
      η 1 / (Nat.card U : ℂ) * ∑ u : U, η u⁻¹ * LinearMap.trace ℂ V (R h * ρ u) := by
  rw [trace_eq_projector]
  unfold projector IsotypicCharacterProjectorR2.operator
  have he : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  simp only [he, LinearMap.comp_smul, map_smul, smul_eq_mul]
  congr 1
  change LinearMap.trace ℂ V (R h * ∑ u : U, η u⁻¹ • ρ u) = _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_smul_comm, map_smul, smul_eq_mul]

variable {Ω : Type} [Group Ω]

/-- If the upper action extends the original representation along the actual
embedding, the formula uses the literal upper character at `h * j(u)`. -/
theorem character_formula_of_extension (ρ : Representation ℂ A V)
    (U : Subgroup A) (η : Irr U) (j : A →* Ω) (X : Representation ℂ Ω V)
    (hX : ∀ g : A, X (j g) = ρ g) (L : Subgroup Ω) (a : L →* MulAut U)
    (hη : ∀ (h : L) (u : U), η (a h u) = η u)
    (hR : ∀ (h : L) (u : U), X h * ρ u = ρ (a h u) * X h) (h : L) :
    (actionRepresentation ρ U η (X.comp L.subtype) a hη hR).character h =
      η 1 / (Nat.card U : ℂ) * ∑ u : U, η u⁻¹ * X.character (h * j u) := by
  trans η 1 / (Nat.card U : ℂ) * ∑ u : U, η u⁻¹ * LinearMap.trace ℂ V ((X.comp L.subtype) h * ρ u)
  · exact character_formula ρ U η (X.comp L.subtype) a hη hR h
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [← hX u]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, Representation.character, map_mul]

end Feit.IsotypicActionTraceR2

