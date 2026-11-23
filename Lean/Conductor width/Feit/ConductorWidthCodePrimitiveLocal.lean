import Feit.ConductorWidthCodePrimitive
import Feit.ConductorWidthSimpleFaithful

/-! Local manuscript hypotheses suffice for the actual code-group character.
Faithfulness of local nontrivial irreducibles is derived from simplicity. -/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct

universe u
theorem codeOrdinary_faithful_primitive
    {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (π : ∀ i, A i →* Multiplicative (ZMod 2))
    (B : Submodule (ZMod 2) (Fin n → ZMod 2))
    (η : ∀ i, OrdinaryIrreducibleCharacter (A i))
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    [∀ i, IsSimpleGroup ((π i).ker)]
    (hne : Pairwise (fun i j => ¬ Nonempty ((π i).ker ≃* (π j).ker)))
    (hna : ∀ i, ∃ x y : (π i).ker, x * y ≠ y * x)
    (hp : ∀ i, (OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i)).IsPrimitive)
    (hnt : ∀ i, (fun x : (π i).ker => (η i).character x.val) ≠ fun _ => 1)
    (hc : ∀ i, Subgroup.centralizer ((π i).ker : Set (A i)) = ⊥) :
    (codeOrdinary A π B η hη).IsPrimitive ∧
      Function.Injective (codeOrdinary A π B η hη).representation := by
  refine ⟨codeOrdinary_isPrimitive A π B η hη hne hp, ?_⟩
  apply codeOrdinary_faithful A π B η hη hc
    (fun i => SimpleProductAutomorphisms.center_eq_bot (hna i))
  intro i
  apply simple_irreducible_faithful_of_nontrivial
  rw [OrdinaryIrreducibleCharacter.ofRepresentation_character]
  exact hnt i

end Feit.ConductorWidth.CodeProduct
