import Feit.ConductorWidthTraceAssembly
import Mathlib.GroupTheory.Rank

/-! # The field-generation upper bound in Theorem A

The dual is the actual finite complex dual of the actual character-field
Galois group. A least generating set supplies original values whose joint
stabilizer is trivial; finite Galois correspondence gives the full field.
-/

noncomputable section
namespace Feit.ConductorWidthTrace

open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

/-- The manuscript's `d(Gal(Q(χ)/Q))`, using Mathlib's minimum size of a
generating set. The finite-dimensional instance is proved from χ itself. -/
def galoisGeneratorNumber : ℕ :=
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  Group.rank (χ.field ≃ₐ[ℚ] χ.field)

open scoped IsMulCommutative in
theorem exists_field_generating_tuple_of_dual_generators {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hgen : Subgroup.closure (Set.range η) = ⊤) :
    ∃ g : Fin n → G, tupleField χ.character g = χ.field := by
  classical
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  choose g hg using fun i => exists_value_stabilizer_le_kernel χ (η i)
  refine ⟨g, ?_⟩
  let ht := tupleField_le χ.character g
  let K : IntermediateField ℚ χ.field := IntermediateField.restrict ht
  have hk : K.fixingSubgroup = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro σ hσ
    change σ = 1
    let ev : ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ) →* ℂˣ :=
      { toFun := fun θ => θ σ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsub : Subgroup.closure (Set.range η) ≤ ev.ker := by
      apply (Subgroup.closure_le ev.ker).mpr
      rintro θ ⟨i, rfl⟩
      change η i σ = 1
      apply hg i σ
      apply (IntermediateField.mem_fixingSubgroup_iff K σ).mp hσ
      exact (IntermediateField.mem_restrict ht _).mpr
        (mem_characterField (χ.character ∘ g) i)
    rw [hgen] at hsub
    by_contra hne
    obtain ⟨θ, hθ⟩ := complexDual_separates hne
    exact hθ (hsub (Subgroup.mem_top θ))
  have hK : K = ⊤ := by
    calc
      K = IntermediateField.fixedField K.fixingSubgroup :=
        (IsGalois.fixedField_fixingSubgroup K).symm
      _ = ⊤ := by rw [hk, IntermediateField.fixedField_bot]
  calc
    tupleField χ.character g = IntermediateField.lift K :=
      (IntermediateField.lift_restrict ht).symm
    _ = χ.field := (congrArg IntermediateField.lift hK).trans
      (IntermediateField.lift_top ℚ χ.field)

open scoped IsMulCommutative in
theorem fieldWidth_le_galoisGeneratorNumber :
    fieldWidth χ.character ≤ galoisGeneratorNumber χ := by
  classical
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  letI := complexDual_finite (A := χ.field ≃ₐ[ℚ] χ.field)
  let D := (χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec D
  let η : Fin s.card → D := fun i => (s.equivFin.symm i).val
  have hrange : Set.range η = (s : Set D) := by
    ext θ
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro hθ
      refine ⟨s.equivFin ⟨θ, hθ⟩, ?_⟩
      exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨θ, hθ⟩)
  have hη : Subgroup.closure (Set.range η) = ⊤ := by rwa [hrange]
  obtain ⟨g, hg⟩ := exists_field_generating_tuple_of_dual_generators χ η hη
  have hw : fieldWidth χ.character ≤ s.card := Nat.sInf_le ⟨g, hg⟩
  rw [hs] at hw
  exact hw.trans_eq (Group.rank_congr (complexDualEquiv
    (A := χ.field ≃ₐ[ℚ] χ.field)))

end Feit.ConductorWidthTrace
