import Feit.ConductorWidthFieldModel
import Feit.ConductorWidthFieldPeriod
import Feit.ConductorWidthFieldInduced
import Feit.ConductorWidthFieldSingle

/-! The actual period character realizes the fixed field in one value.
Only the primitive-root linear independence is left to the separate
squarefree arithmetic theorem; all representation and field deductions are
proved on the original semidirect product. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidth.FieldModel

variable (c : ℕ) [hc : NeZero c] (H : Subgroup (Galois c))
local instance realisationGaloisFintype : Fintype (Galois c) := Fintype.ofFinite _
local instance realisationSubgroupFintype : Fintype H := Fintype.ofFinite _

def fixed : IntermediateField ℚ ℂ := IntermediateField.lift (IntermediateField.fixedField H)

theorem character_mem_fixed (g : Group c H) : (ordinary c H).character g ∈ fixed c H := by
  by_cases hg : g.right = 1
  · have he : g = SemidirectProduct.inl g.left := by
      apply SemidirectProduct.ext
      · rfl
      · exact hg
    rw [he, character_inl]
    apply (IntermediateField.mem_lift _).mpr
    exact FieldPeriod.orbitSum_mem_fixedField H (g.left.val : Ambient c)
  · rw [character_off_cyclic c H g hg]
    exact (fixed c H).zero_mem

theorem characterField_le_fixed : characterField (ordinary c H).character ≤ fixed c H :=
  characterField_le_iff.mpr (character_mem_fixed c H)

theorem valueField_generator
    (hlin : LinearIndependent ℚ (fun σ : Galois c => σ (zeta c))) :
    valueField (ordinary c H).character (SemidirectProduct.inl (generator c)) = fixed c H := by
  unfold valueField
  rw [character_generator, ← IntermediateField.lift_adjoin_simple]
  exact congrArg IntermediateField.lift
    (FieldPeriod.adjoin_orbitSum_eq_fixedField H (zeta c) hlin)

theorem characterField_eq_fixed
    (hlin : LinearIndependent ℚ (fun σ : Galois c => σ (zeta c))) :
    characterField (ordinary c H).character = fixed c H := by
  apply le_antisymm (characterField_le_fixed c H)
  rw [← valueField_generator c H hlin]
  exact valueField_le _ _

theorem induced_faithful_line :
    ∃ ψ : OrdinaryIrreducibleCharacter (FieldOrbit.base (action c H)),
      ψ.degree = 1 ∧ Function.Injective ψ.character ∧
      (ordinary c H).character = inducedCharacterFunction (FieldOrbit.base (action c H)) ψ.character := by
  rw [ordinary_character]
  exact FieldOrbit.character_induced_faithful_line (action c H) (line c) (line_faithful c)

theorem fixed_widths_one
    (hlin : LinearIndependent ℚ (fun σ : Galois c => σ (zeta c)))
    (hne : fixed c H ≠ ⊥) :
    width (ordinary c H).character = 1 ∧ fieldWidth (ordinary c H).character = 1 := by
  exact widths_one_of_single_value _
    ⟨c, NeZero.pos c, (characterField_le_fixed c H).trans (IntermediateField.lift_le _)⟩
    (by rwa [characterField_eq_fixed c H hlin])
    (SemidirectProduct.inl (generator c))
    (by rw [valueField_generator c H hlin, characterField_eq_fixed c H hlin])

variable (F : IntermediateField ℚ ℂ) (hF : F ≤ Ambient c)

def fixing : Subgroup (Galois c) := (IntermediateField.restrict hF).fixingSubgroup

include hc in
theorem fixed_fixing : fixed c (fixing c F hF) = F := by
  letI : IsGalois ℚ (Ambient c) := cyclotomicField_isGalois c
  have he : IntermediateField.fixedField (IntermediateField.restrict hF).fixingSubgroup =
      IntermediateField.restrict hF :=
    @IsGalois.fixedField_fixingSubgroup ℚ inferInstance (Ambient c) inferInstance
      inferInstance (IntermediateField.restrict hF) inferInstance (cyclotomicField_isGalois c)
  exact (congrArg IntermediateField.lift he).trans (IntermediateField.lift_restrict hF)

theorem realises_field_in_one_value
    (hlin : LinearIndependent ℚ (fun σ : Galois c => σ (zeta c))) (hne : F ≠ ⊥) :
    (ordinary c (fixing c F hF)).field = F ∧
      valueField (ordinary c (fixing c F hF)).character
        (SemidirectProduct.inl (generator c)) = F ∧
      width (ordinary c (fixing c F hF)).character = 1 ∧
      fieldWidth (ordinary c (fixing c F hF)).character = 1 := by
  have hf := fixed_fixing c F hF
  refine ⟨?_, ?_, fixed_widths_one c (fixing c F hF) hlin (by rwa [hf])⟩
  · exact (characterField_eq_fixed c (fixing c F hF) hlin).trans hf
  · exact (valueField_generator c (fixing c F hF) hlin).trans hf

end Feit.ConductorWidth.FieldModel
