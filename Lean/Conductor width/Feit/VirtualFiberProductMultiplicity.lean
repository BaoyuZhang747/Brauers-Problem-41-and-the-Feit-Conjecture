import Feit.VirtualFiberProductTensor
import Feit.VirtualFiberProductTransport

/-!
# The virtual multiplicity character on the prescribed common quotient

For actual extensions of the prescribed irreducible normal characters,
construct the tensor-with-dual representation, its quotient Hom character,
and the actual integral virtual character on E. The source pairing-one
hypothesis implies virtual degree one. No multiplicity representation,
normal tensor irreducibility, or virtual-degree conclusion is assumed.
-/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A B E V W : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (πA : A →* E) (πB : B →* E)
  (hA : Function.Surjective πA) (hB : Function.Surjective πB)
  (χ : Irr πA.ker) (θ : Irr πB.ker)
  (X0 : Representation ℂ A V) (Y : Representation ℂ B W)
  (hX : ∀ n : πA.ker, X0.character n.val = χ n)
  (hY : ∀ m : πB.ker, Y.character m.val = θ m)

include hX in
theorem upper_normal_irreducible : Representation.IsIrreducible (X0.comp πA.ker.subtype) := by
  have := χ.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq χ.realization.representation
  funext n
  change χ.realization.character n = X0.character n.val
  rw [χ.realization_character, hX]

include hY in
theorem lower_normal_irreducible : Representation.IsIrreducible (Y.comp πB.ker.subtype) := by
  have := θ.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq θ.realization.representation
  funext m
  change θ.realization.character m = Y.character m.val
  rw [θ.realization_character, hY]

include hX hY in
theorem tensor_normal_irreducible_of_extensions :
    Representation.IsIrreducible ((tensorRepresentation πA πB X0 Y).comp (normal πA πB).subtype) := by
  have := upper_normal_irreducible πA χ X0 hX
  have := lower_normal_irreducible πB θ Y hY
  exact tensorRepresentation_normal_irreducible πA πB X0 Y

include hX hY in
theorem tensor_normal_character_of_extensions (x : πA.ker × πB.ker) :
    (tensorRepresentation πA πB X0 Y).character (normalInclusion πA πB x) = χ x.1 * θ x.2⁻¹ := by
  rw [tensorRepresentation_character]
  change X0.character x.1.val * Y.character x.2.val⁻¹ = χ x.1 * θ x.2⁻¹
  rw [hX]
  exact congrArg (fun z => χ x.1 * z) (hY x.2⁻¹)

/-- The actual integral virtual character of E in the source proof. -/
def tensorMultiplicity (β : VirtualCharacter (Ambient πA πB)) : VirtualCharacter E := by
  letI := tensor_normal_irreducible_of_extensions πA πB χ θ X0 Y hX hY
  exact quotientMultiplicity πA πB (tensorRepresentation πA πB X0 Y) hA hB β

/-- The multiplicity-one hypothesis yields degree one on the original E.
The inverse value is the literal contragredient character convention. -/
theorem tensorMultiplicity_degree_one (β : VirtualCharacter (Ambient πA πB))
    (hβ : characterInnerProduct (fun x : πA.ker × πB.ker => χ x.1 * θ x.2⁻¹)
      (fun x => VirtualCharacter.character β (normalInclusion πA πB x)) = 1) :
    VirtualCharacter.degree (tensorMultiplicity πA πB hA hB χ θ X0 Y hX hY β) = 1 := by
  letI := tensor_normal_irreducible_of_extensions πA πB χ θ X0 Y hX hY
  apply quotientMultiplicity_degree_one
  simpa only [tensor_normal_character_of_extensions πA πB χ θ X0 Y hX hY] using hβ

end Feit.VirtualFiberProduct
