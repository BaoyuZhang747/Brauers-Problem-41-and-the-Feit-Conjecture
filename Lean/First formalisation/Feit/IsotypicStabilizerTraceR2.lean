import Feit.IsotypicCharacterProjectorR2
import Feit.OrdinaryCharacterAction
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The actual character-stabilizer action on the isotypic subspace

This assembles the explicit projector with the literal normalizer stabilizer
in `selector_sample.tex`, Lemma `cla:projector`.
-/

noncomputable section
open scoped Classical

namespace Feit.IsotypicStabilizerTraceR2

open Representation IsotypicCharacterProjectorR2

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

local instance (U : Subgroup A) : Fintype U := Fintype.ofFinite U

/-- The actual stabilizer of the irreducible character in the normalizer. -/
def stabilizer (U : Subgroup A) (η : Irr U) : Subgroup (Subgroup.normalizer (U : Set A)) :=
  (MulAction.stabilizer (MulAut U) η).comap U.normalizerMonoidHom

/-- Its literal inclusion into the ambient finite group. -/
def inclusion (U : Subgroup A) (η : Irr U) : stabilizer U η →* A :=
  (Subgroup.normalizer (U : Set A)).subtype.comp (stabilizer U η).subtype

omit [Finite A] in
theorem character_fixed (U : Subgroup A) (η : Irr U) (y : stabilizer U η) (u : U) :
    η (U.normalizerMonoidHom y.val u) = η u := by
  apply (Irr.automorphism_eq_self_iff _ η).mp
  exact y.property

/-- The explicit projector on the ambient representation, restricted to `U`. -/
def projector (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) : Module.End ℂ V :=
  operator η.realization.representation (ρ.comp U.subtype)

theorem projector_idempotent (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    (projector ρ U η).comp (projector ρ U η) = projector ρ U η := by
  let : IsIrreducible η.realization.representation := η.realization.irreducible
  have h := moduleOperator_idempotent η.realization.representation (ρ.comp U.subtype)
  ext x
  exact congrArg (Representation.asModuleEquiv (ρ.comp U.subtype))
    (LinearMap.congr_fun h ((Representation.asModuleEquiv (ρ.comp U.subtype)).symm x))

omit [FiniteDimensional ℂ V] in
theorem projector_commutes (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (y : stabilizer U η) :
    (ρ (inclusion U η y)).comp (projector ρ U η) =
      (projector ρ U η).comp (ρ (inclusion U η y)) := by
  classical
  unfold projector operator
  simp only [LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  simp only [← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, MonoidHom.comp_apply, ← map_mul]
  refine Fintype.sum_equiv (U.normalizerMonoidHom y.val).toEquiv _ _ ?_
  intro u
  change η.realization.character u⁻¹ • ρ (inclusion U η y * u) =
    η.realization.character (U.normalizerMonoidHom y.val u)⁻¹ •
      ρ ((U.normalizerMonoidHom y.val u : U) * inclusion U η y)
  rw [η.realization_character, ← map_inv,
    character_fixed U η y u⁻¹]
  congr 1
  congr 1
  change (y.val : A) * (u : A) = ((y.val : A) * u * (y.val : A)⁻¹) * y.val
  group

/-- The concrete isotypic subspace, as the range of the proved projector. -/
def space (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) : Submodule ℂ V :=
  LinearMap.range (projector ρ U η)

/-- This subspace is exactly the actual `η`-isotypic component, not merely a
chosen subspace with the expected dimension. -/
theorem mem_space_iff_isotypic (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (v : V) : v ∈ space ρ U η ↔
      (Representation.asModuleEquiv (ρ.comp U.subtype)).symm v ∈
        isotypicComponent (MonoidAlgebra ℂ U) (Representation.asModule (ρ.comp U.subtype))
          η.realization.representation.asModule := by
  let : IsIrreducible η.realization.representation := η.realization.irreducible
  rw [← range_moduleOperator η.realization.representation (ρ.comp U.subtype)]
  rfl

omit [FiniteDimensional ℂ V] in
theorem space_stable (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (y : stabilizer U η) :
    space ρ U η ≤ (space ρ U η).comap (ρ (inclusion U η y)) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨ρ (inclusion U η y) x, ?_⟩
  exact (LinearMap.congr_fun (projector_commutes ρ U η y) x).symm

/-- The actual stabilizer representation on the isotypic subspace. -/
def representation (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    Representation ℂ (stabilizer U η) (space ρ U η) :=
  Representation.subrepresentation (ρ.comp (inclusion U η))
    (space ρ U η) (space_stable ρ U η)

theorem trace_eq_projector_trace (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (y : stabilizer U η) :
    (representation ρ U η).character y =
      LinearMap.trace ℂ V ((ρ (inclusion U η y)).comp (projector ρ U η)) := by
  let p : V →ₗ[ℂ] space ρ U η := (projector ρ U η).rangeRestrict
  let i : space ρ U η →ₗ[ℂ] V := (space ρ U η).subtype
  have hpi : p.comp i = 1 := by
    ext x
    obtain ⟨v, hv⟩ := x.property
    change projector ρ U η x.val = x.val
    rw [← hv]
    exact LinearMap.congr_fun (projector_idempotent ρ U η) v
  have h : i.comp (((representation ρ U η) y).comp p) =
      (ρ (inclusion U η y)).comp (projector ρ U η) := by
    ext x
    rfl
  symm
  rw [← h, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hpi]
  rfl

/-- The source projector formula for the actual stabilizer trace. Multiplicity
one is not needed for this formula. -/
theorem character_formula (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (y : stabilizer U η) :
    (representation ρ U η).character y = η 1 / (Nat.card U : ℂ) *
      ∑ u : U, η u⁻¹ * ρ.character (inclusion U η y * u) := by
  rw [trace_eq_projector_trace]
  unfold projector operator
  have hη : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  simp only [hη, LinearMap.comp_smul, map_smul, smul_eq_mul]
  congr 1
  change LinearMap.trace ℂ V (ρ (inclusion U η y) * ∑ u : U, η u⁻¹ • ρ u) = _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← map_mul]
  rfl

theorem field_le (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U) :
    characterField (representation ρ U η).character ≤ characterField ρ.character ⊔ η.field := by
  apply characterField_le_iff.mpr
  intro y
  rw [character_formula]
  have hleft : characterField ρ.character ≤ characterField ρ.character ⊔ η.field := le_sup_left
  have hright : η.field ≤ characterField ρ.character ⊔ η.field := le_sup_right
  apply IntermediateField.mul_mem
  · exact IntermediateField.div_mem _
      (hright (mem_characterField η 1)) (IntermediateField.natCast_mem _ _)
  · apply IntermediateField.sum_mem
    intro u _
    exact IntermediateField.mul_mem _ (hright (mem_characterField η u⁻¹))
      (hleft (mem_characterField ρ.character _))

omit [Finite A] in
/-- `U` lies in its character stabilizer by the class-function property. -/
def subgroupInclusion (U : Subgroup A) (η : Irr U) : U →* stabilizer U η where
  toFun u := ⟨⟨u, U.le_normalizer u.property⟩, by
    apply (Irr.automorphism_eq_self_iff _ η).mpr
    intro v
    exact η.apply_conj v u⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The dimension of the actual isotypic space is derived from multiplicity
one and the trace of the proved idempotent. -/
theorem finrank_space (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hmult : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1) :
    Module.finrank ℂ (space ρ U η) = η.degree := by
  have hη : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  have ht := trace_eq_projector_trace ρ U η 1
  simp only [Representation.char_one, map_one, ← Module.End.mul_eq_comp, one_mul] at ht
  have hp := trace_operator η.realization.representation (ρ.comp U.subtype)
  rw [hη] at hp
  have hpair : (Nat.card U : ℂ)⁻¹ *
      ∑ u : U, Representation.character (ρ.comp U.subtype) u * η u⁻¹ = 1 := hmult
  rw [hpair, mul_one, Irr.apply_one] at hp
  change (Module.finrank ℂ (space ρ U η) : ℂ) = LinearMap.trace ℂ V (projector ρ U η) at ht
  exact_mod_cast ht.trans hp

set_option backward.isDefEq.respectTransparency false in
/-- Multiplicity one produces an actual equivalence between `η` and the
restriction of the stabilizer representation to `U`. -/
theorem nonempty_restriction_equiv (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hmult : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1) :
    Nonempty (Equiv η.realization.representation
      ((representation ρ U η).comp (subgroupInclusion U η))) := by
  let : IsIrreducible η.realization.representation := η.realization.irreducible
  have hη : η.realization.representation.character = (η : U → ℂ) := η.realization_character
  have hpair : characterInnerProduct η.realization.representation.character
      (Representation.character (ρ.comp U.subtype)) ≠ 0 := by
    rw [hη]
    change characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) ≠ 0
    rw [hmult]
    exact one_ne_zero
  obtain ⟨f, hf⟩ := (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    η.realization.representation (ρ.comp U.subtype)).mp hpair
  have hfix : ∀ v, projector ρ U η (f v) = f v := by
    have hn := operator_natural η.realization.representation η.realization.representation
      (ρ.comp U.subtype) f
    rw [operator_on_irreducible η.realization.representation η.realization.representation,
      if_pos (show Nonempty (Equiv η.realization.representation η.realization.representation)
        from ⟨Representation.Equiv.refl _⟩)] at hn
    intro v
    exact LinearMap.congr_fun hn v
  let f' : IntertwiningMap η.realization.representation
      ((representation ρ U η).comp (subgroupInclusion U η)) :=
    { toLinearMap := f.toLinearMap.codRestrict (space ρ U η) (fun v => ⟨f v, hfix v⟩)
      isIntertwining' := by
        intro u
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        exact IntertwiningMap.isIntertwining _ _ f u v }
  have hinj : Function.Injective f' := by
    intro x y h
    exact (IsIrreducible.injective_or_eq_zero f).resolve_right hf
      (congrArg Subtype.val h)
  have hdim : Module.finrank ℂ (Fin η.realization.dimension → ℂ) =
      Module.finrank ℂ (space ρ U η) := by
    rw [finrank_space ρ U η hmult]
    simp [Irr.degree, OrdinaryIrreducibleCharacter.degree]
  exact ⟨f'.ofBijective ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩⟩

theorem restriction_character (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hmult : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1) (u : U) :
    (representation ρ U η).character (subgroupInclusion U η u) = η u := by
  obtain ⟨e⟩ := nonempty_restriction_equiv ρ U η hmult
  exact (congrFun (Representation.char_iso e) u).symm.trans
    (congrFun η.realization_character u)

/-- Both source field inclusions follow from the actual subspace character. -/
theorem field_bounds (ρ : Representation ℂ A V) (U : Subgroup A) (η : Irr U)
    (hmult : characterInnerProduct (η : U → ℂ) (ρ.character ∘ U.subtype) = 1) :
    η.field ≤ characterField (representation ρ U η).character ∧
      characterField (representation ρ U η).character ≤ characterField ρ.character ⊔ η.field := by
  refine ⟨characterField_le_iff.mpr ?_, field_le ρ U η⟩
  intro u
  rw [← restriction_character ρ U η hmult u]
  exact mem_characterField _ _

/-- Literal `cla:projector`: the input characters are actual irreducible
characters, the stabilizer action and isotypic subspace are constructed, and
both field bounds are consequences of the multiplicity-one hypothesis. -/
theorem source_projector (χ : Irr A) (U : Subgroup A) (η : Irr U)
    (hmult : characterInnerProduct (η : U → ℂ) ((χ : A → ℂ) ∘ U.subtype) = 1) :
    (∀ y : stabilizer U η,
      (representation χ.realization.representation U η).character y =
        η 1 / (Nat.card U : ℂ) * ∑ u : U, η u⁻¹ * χ (inclusion U η y * u)) ∧
    η.field ≤ characterField (representation χ.realization.representation U η).character ∧
      characterField (representation χ.realization.representation U η).character ≤
        χ.field ⊔ η.field := by
  have hχ : χ.realization.representation.character = (χ : A → ℂ) := χ.realization_character
  refine ⟨?_, ?_⟩
  · intro y
    simpa only [hχ] using character_formula χ.realization.representation U η y
  · simpa only [hχ, Irr.field] using field_bounds χ.realization.representation U η (by rwa [hχ])

end Feit.IsotypicStabilizerTraceR2
