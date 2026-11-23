import Feit.WreathTensorIrreducibility
import Feit.WreathFunctor
import Feit.TensorCharacterFields

/-!
# Irreducible normal restrictions and their fields in wreath extensions

An ordinary representation extending an irreducible subgroup representation
has an actual irreducible tensor-power restriction on the product subgroup.
The positive tensor power has the same value field as the original character.
-/

noncomputable section
namespace Feit.WreathTensor

open scoped TensorProduct BigOperators
open PermutationWreathProduct

variable {T H A E : Type*} [Group T] [Finite T] [Group H] [Group A]
  [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ} (a : A →* Equiv.Perm (Fin n)) (j : T →* H)
  (R : Representation ℂ H E)

/-- The literal product-subgroup map into the ambient wreath group. -/
def normalBaseMap : (Fin n → T) →* PermutationWreathProduct H a :=
  (mapCoefficients a j).comp baseEmbedding

omit [Finite T] [FiniteDimensional ℂ E] in
/-- Restricting the tensor action along the actual product inclusion is the
tensor product of the original restricted representation. -/
theorem normalBase_comp :
    (representation a R).comp (normalBaseMap a j) =
      (representation a (R.comp j)).comp baseEmbedding := by
  rw [normalBaseMap, ← MonoidHom.comp_assoc, tensorRepresentation_comp]

/-- No irreducibility of the tensor action is assumed. -/
theorem normalBase_irreducible [Representation.IsIrreducible (R.comp j)] :
    Representation.IsIrreducible ((representation a R).comp (normalBaseMap a j)) := by
  rw [normalBase_comp]
  exact base_irreducible a (R.comp j)

/-- In particular the full wreath action extending this normal restriction
is irreducible, even if its ambient group is larger than the normal group. -/
theorem extension_irreducible [Representation.IsIrreducible (R.comp j)] :
    Representation.IsIrreducible (representation a R) := by
  let := normalBase_irreducible a j R
  exact irreducible_of_comp (representation a R) (normalBaseMap a j)

/-- The source's actual prescribed irreducible character gives the exact
normal tensor trace, independent of the coordinate realization. -/
theorem normalBase_character (χ : OrdinaryIrreducibleCharacter T)
    (hχ : ∀ t, R.character (j t) = χ.character t) (g : Fin n → T) :
    (representation a R).character (normalBaseMap a j g) =
      tensorPowerCharacter χ n g := by
  change (representation a R).character (baseEmbedding (fun i => j (g i))) = _
  rw [character_base]
  simp only [hχ, tensorPowerCharacter, tensorProductCharacter]

/-- Positive tensor powers preserve precisely the original field of values. -/
theorem normalBase_characterField (χ : OrdinaryIrreducibleCharacter T)
    (hχ : ∀ t, R.character (j t) = χ.character t) (hn : 0 < n) :
    characterField (fun g => (representation a R).character (normalBaseMap a j g)) = χ.field := by
  have heq : (fun g => (representation a R).character (normalBaseMap a j g)) =
      tensorPowerCharacter χ n := funext (normalBase_character a j R χ hχ)
  rw [heq]
  exact characterField_tensorPowerCharacter χ hn

end Feit.WreathTensor
