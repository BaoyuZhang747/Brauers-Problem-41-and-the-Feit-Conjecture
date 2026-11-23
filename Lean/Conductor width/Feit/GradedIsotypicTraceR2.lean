import Feit.IsotypicStabilizerTraceR2
import Feit.OrdinaryRealization

/-! The graded selector uses the whole isotypic space and assumes that its
actual stabilizer action is irreducible. Its multiplicity in the original
restriction is then proved, without a multiplicity-one input. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.GradedIsotypicTraceR2
open Representation IsotypicCharacterProjectorR2 IsotypicStabilizerTraceR2

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance (U : Subgroup A) : Fintype U := Fintype.ofFinite U

/-- The actual inclusion of the isotypic action into the original stabilizer
restriction. -/
def inclusionIntertwiner (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    IntertwiningMap (representation ρ U η) (ρ.comp (inclusion U η)) where
  toLinearMap := (space ρ U η).subtype
  isIntertwining' _ := rfl

/-- The same weighted projector on the actual isotypic space is the identity. -/
theorem projector_on_space (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    operator η.realization.representation
      ((representation ρ U η).comp (subgroupInclusion U η)) = 1 := by
  let i : IntertwiningMap
      ((representation ρ U η).comp (subgroupInclusion U η)) (ρ.comp U.subtype) :=
    { toLinearMap := (space ρ U η).subtype
      isIntertwining' _ := rfl }
  have hn := operator_natural η.realization.representation
    ((representation ρ U η).comp (subgroupInclusion U η)) (ρ.comp U.subtype) i
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have he := (LinearMap.congr_fun hn v).symm
  change (operator η.realization.representation
      ((representation ρ U η).comp (subgroupInclusion U η)) v : V) =
    projector ρ U η v.val at he
  change _ = v.val
  rw [he]
  obtain ⟨w, hw⟩ := v.property
  rw [← hw]
  exact LinearMap.congr_fun (projector_idempotent ρ U η) w

/-- Every stabilizer intertwiner from the whole isotypic space has image
in that same space. This is what rules out a second copy of its character. -/
theorem intertwiner_image_mem (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (f : IntertwiningMap (representation ρ U η) (ρ.comp (inclusion U η)))
    (v : space ρ U η) : f v ∈ space ρ U η := by
  let fU : IntertwiningMap
      ((representation ρ U η).comp (subgroupInclusion U η)) (ρ.comp U.subtype) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' u := f.isIntertwining' (subgroupInclusion U η u) }
  have hn := operator_natural η.realization.representation
    ((representation ρ U η).comp (subgroupInclusion U η)) (ρ.comp U.subtype) fU
  rw [projector_on_space] at hn
  refine ⟨f v, ?_⟩
  exact LinearMap.congr_fun hn v

/-- Factor the actual equivariant Hom space through the actual isotypic image. -/
def factorIntertwiner (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    IntertwiningMap (representation ρ U η) (ρ.comp (inclusion U η)) →ₗ[ℂ]
      IntertwiningMap (representation ρ U η) (representation ρ U η) where
  toFun f :=
    { toLinearMap := f.toLinearMap.codRestrict (space ρ U η) (intertwiner_image_mem ρ U η f)
      isIntertwining' y := by
        ext v
        exact congrArg Subtype.val (show
          (⟨f ((representation ρ U η) y v), intertwiner_image_mem ρ U η f _⟩ : space ρ U η) =
          ⟨ρ (inclusion U η y) (f v), space_stable ρ U η y (intertwiner_image_mem ρ U η f v)⟩ from
          Subtype.ext (IntertwiningMap.isIntertwining _ _ f y v)) }
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl

/-- The actual Hom space is the endomorphism space of the isotypic action. -/
def intertwinerEquiv (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    IntertwiningMap (representation ρ U η) (ρ.comp (inclusion U η)) ≃ₗ[ℂ]
      IntertwiningMap (representation ρ U η) (representation ρ U η) where
  __ := factorIntertwiner ρ U η
  invFun f := (inclusionIntertwiner ρ U η).comp f
  left_inv f := by ext v; rfl
  right_inv f := by ext v; rfl

/-- Source multiplicity one follows from irreducibility of the full isotypic
action; it is not required as an input. -/
theorem multiplicity_one (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    [IsIrreducible (representation ρ U η)] :
    characterInnerProduct (representation ρ U η).character
      (Representation.character (ρ.comp (inclusion U η))) = 1 := by
  rw [characterInnerProduct_eq_finrank, (intertwinerEquiv ρ U η).finrank_eq,
    IsIrreducible.finrank_intertwiningMap_self, Nat.cast_one]

omit [Finite A] in
/-- A degree-one irreducible has the literal multiplicative values of its
actual determinant character. -/
theorem linear_value (U : Subgroup A) (η : Irr U) (hη : η.degree = 1) (u : U) :
    η u = (η.realization.determinantCharacter u : ℂ) := by
  rw [← η.realization_character]
  exact η.realization.character_eq_determinant_of_degree_one hη u

omit [FiniteDimensional ℂ V] in
/-- For linear eta, the actual weighted projector has image in the literal
eta-eigenspace of every subgroup element. -/
theorem subgroup_projector_scalar (ρ : Representation ℂ A V) (U : Subgroup A)
    (η : Irr U) (hη : η.degree = 1) (u : U) :
    (ρ u).comp (projector ρ U η) = η u • projector ρ U η := by
  have he : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  unfold projector operator
  simp only [he]
  simp only [← Module.End.mul_eq_comp]
  rw [mul_smul_comm, smul_comm (η u) (η 1 / (Nat.card U : ℂ))]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ ?_
  intro v
  simp only [mul_smul_comm, Equiv.coe_mulLeft, smul_smul]
  have hc : η v⁻¹ = η u * η (u * v)⁻¹ := by
    let ℓ := η.realization.determinantCharacter
    have hu : ℓ v⁻¹ = ℓ u * ℓ (u * v)⁻¹ := by
      simp [mul_inv_rev, mul_comm]
    simpa only [linear_value U η hη, Units.val_mul] using
      congrArg (fun z : ℂˣ => (z : ℂ)) hu
  rw [hc]
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, map_mul]

omit [FiniteDimensional ℂ V] in
/-- The original subgroup acts by the linear character on every vector of
the whole isotypic space, whatever its dimension. -/
theorem restriction_scalar (ρ : Representation ℂ A V) (U : Subgroup A)
    (η : Irr U) (hη : η.degree = 1) (u : U) :
    representation ρ U η (subgroupInclusion U η u) =
      η u • (1 : Module.End ℂ (space ρ U η)) := by
  ext v
  obtain ⟨w, hw⟩ := v.property
  change ρ u v.val = η u • v.val
  rw [← hw]
  exact LinearMap.congr_fun (subgroup_projector_scalar ρ U η hη u) w

/-- The source restriction is degree times theta, derived from actual scalar
action on W. -/
theorem restriction_character (ρ : Representation ℂ A V) (U : Subgroup A)
    (η : Irr U) (hη : η.degree = 1) (u : U) :
    (representation ρ U η).character (subgroupInclusion U η u) =
      (Module.finrank ℂ (space ρ U η) : ℂ) * η u := by
  change LinearMap.trace ℂ _ _ = _
  rw [restriction_scalar ρ U η hη, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

/-- Both graded field bounds, with irreducibility supplying the nonzero
degree needed for division. No source field-inclusion assumption is needed. -/
theorem field_bounds (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hη : η.degree = 1) [IsIrreducible (representation ρ U η)] :
    η.field ≤ characterField (representation ρ U η).character ∧
      characterField (representation ρ U η).character ≤ characterField ρ.character ⊔ η.field := by
  refine ⟨characterField_le_iff.mpr ?_, IsotypicStabilizerTraceR2.field_le ρ U η⟩
  have : Nontrivial (representation ρ U η).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (stabilizer U η)) _
  have : Nontrivial (space ρ U η) := (representation ρ U η).asModuleEquiv.symm.nontrivial
  have hd : (Module.finrank ℂ (space ρ U η) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  intro u
  have he : η u = (representation ρ U η).character (subgroupInclusion U η u) /
      (Module.finrank ℂ (space ρ U η) : ℂ) := by
    rw [restriction_character ρ U η hη]
    field_simp
  rw [he]
  exact IntermediateField.div_mem _ (mem_characterField _ _)
    (IntermediateField.natCast_mem _ _)

/-- The source graded trace has coefficient exactly one over the subgroup order. -/
theorem character_formula (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hη : η.degree = 1) (y : stabilizer U η) :
    (representation ρ U η).character y = (Nat.card U : ℂ)⁻¹ *
      ∑ u : U, η u⁻¹ * ρ.character (inclusion U η y * u) := by
  rw [IsotypicStabilizerTraceR2.character_formula, Irr.apply_one, hη, Nat.cast_one, one_div]

end Feit.GradedIsotypicTraceR2






