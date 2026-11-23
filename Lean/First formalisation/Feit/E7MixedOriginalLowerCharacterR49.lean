import Feit.CyclotomicClosure
import Feit.E7MixedOriginalNormalRestrictionR49
import Feit.LinearCharacters

/-! Interpret the SAME constructed normal line on the literal original
intersection S intersect H. This gives the ordinary lower character,
its exact trace and its exact field, using the existing linear-character
constructor and surjective character-field transport. -/
noncomputable section
namespace Feit.E7MixedOriginalLowerCharacterR49

variable {A : Type*} [Group A] (N H : Subgroup A)

def intersectionMap : (N⊓H : Subgroup A)→*N.subgroupOf H where
  toFun x := ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem intersectionMap_surjective : Function.Surjective (intersectionMap N H) := by
  intro x
  exact ⟨⟨x.val.val,x.property,x.val.property⟩,rfl⟩

theorem exists_original_lower_character
    (line : N.subgroupOf H→*ℂˣ) (Q : H→cyclotomicClosureˣ)
    (hline : ∀ n : N.subgroupOf H,
      (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ))
    (K : IntermediateField ℚ ℂ)
    (hfield : characterField (fun n => (line n : ℂ))=K) :
    ∃ beta : OrdinaryIrreducibleCharacter (N⊓H : Subgroup A),
      (∀ x : (N⊓H : Subgroup A),
        beta.character x=((Q ⟨x.val,x.property.2⟩ : cyclotomicClosure) : ℂ)) ∧
      beta.field=K ∧ beta.degree=1 := by
  let ell := line.comp (intersectionMap N H)
  let beta := OrdinaryIrreducibleCharacter.ofLinearCharacter ell
  have htrace : beta.character=fun x => (ell x : ℂ) :=
    funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell)
  refine ⟨beta,?_,?_,OrdinaryIrreducibleCharacter.ofLinearCharacter_degree ell⟩
  · intro x
    rw [htrace]
    exact hline (intersectionMap N H x)
  · change characterField beta.character=K
    rw [htrace]
    exact (characterField_comp_eq_of_surjective (fun n => (line n : ℂ))
      (intersectionMap N H) (intersectionMap_surjective N H)).trans hfield

#check intersectionMap
#check intersectionMap_surjective
#check exists_original_lower_character
end Feit.E7MixedOriginalLowerCharacterR49
