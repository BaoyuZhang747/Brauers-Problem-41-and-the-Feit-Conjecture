import Feit.CharacterFieldProjectorR12

/-! The coefficient projector on a simple module is zero or identity.
Identity identifies the entire actual complexified representation with
its prescribed isotypic component and hence gives its character multiple. -/
noncomputable section
namespace Feit.CharacterFieldSimpleProjectorR12
open Representation CharacterFieldProjectorR12

variable {G : Type*} [Group G] [Fintype G]
  (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem operator_natural (R : Representation k G (ι → k))
    (S : Representation k G (κ → k)) (f : IntertwiningMap R S) :
    (operator k χ hχ S).comp f.toLinearMap =
      f.toLinearMap.comp (operator k χ hχ R) := by
  unfold operator
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun y => value k χ hχ g⁻¹ • y)
    (IntertwiningMap.isIntertwining R S f g x).symm

theorem operator_eq_one_of_simple (R : Representation k G (ι → k))
    [IsIrreducible R] (hne : operator k χ hχ R ≠ 0) :
    operator k χ hχ R = 1 := by
  have hf : intertwiner k χ hχ R ≠ 0 := by
    intro hz
    exact hne (congrArg IntertwiningMap.toLinearMap hz)
  have hinj := (IsIrreducible.injective_or_eq_zero
    (intertwiner k χ hχ R)).resolve_right hf
  apply LinearMap.ext
  intro x
  apply hinj
  exact LinearMap.congr_fun (operator_idempotent k χ hχ R) x

set_option backward.isDefEq.respectTransparency false in
theorem exists_character_multiple (R : Representation k G (ι → k))
    (hone : operator k χ hχ R = 1) :
    ∃ m : ℕ, (coordinateScalarExtension k.subtype R).character =
      fun g => (m : ℂ) * χ g := by
  let S := coordinateScalarExtension k.subtype R
  letI : IsIrreducible χ.realization.representation := χ.realization.irreducible
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have ho : IsotypicCharacterProjectorR2.operator χ.realization.representation S = 1 := by
    rw [← operator_extension k χ hχ R, hone, map_one]
  have hm : IsotypicCharacterProjectorR2.moduleOperator
      χ.realization.representation S = 1 := by
    ext x
    apply S.asModuleEquiv.injective
    exact LinearMap.congr_fun ho (S.asModuleEquiv x)
  have ht : isotypicComponent (MonoidAlgebra ℂ G) S.asModule
      χ.realization.representation.asModule = ⊤ := by
    rw [← IsotypicCharacterProjectorR2.range_moduleOperator, hm]
    exact LinearMap.range_id
  obtain ⟨m, hc⟩ := exists_character_multiple_of_isIsotypicOfType
    χ.realization.representation S (isotypicComponent_eq_top_iff.mp ht)
  have hchar : χ.realization.representation.character = (χ : G → ℂ) :=
    χ.realization_character
  rw [hchar] at hc
  exact ⟨m, hc⟩

end Feit.CharacterFieldSimpleProjectorR12
