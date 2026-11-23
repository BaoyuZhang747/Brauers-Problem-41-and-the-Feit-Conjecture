import Feit.VirtualFiberProductMultiplicity
import Feit.ComplexCharacterConjugation
import Feit.InductionConstituents

/-! The literal conjugate-character and pairing convention in exc:virtual-determinant. -/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A B E V W : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable (πA : A →* E) (πB : B →* E)

theorem irr_inv {G : Type*} [Group G] [Finite G] (χ : Irr G) (g : G) :
    χ g⁻¹ = star (χ g) := by
  have h := ComplexCharacterConjugation.character_inv χ.realization.representation g
  change χ.realization.character g⁻¹ = star (χ.realization.character g) at h
  simpa only [χ.realization_character] using h

omit [Finite A] in
theorem tensorRepresentation_character_conjugate
    (X0 : Representation ℂ A V) (Y : Representation ℂ B W) (d : Ambient πA πB) :
    (tensorRepresentation πA πB X0 Y).character d =
      X0.character d.val.1 * star (Y.character d.val.2) := by
  rw [tensorRepresentation_character, ComplexCharacterConjugation.character_inv]

variable (hA : Function.Surjective πA) (hB : Function.Surjective πB)
  (χ : Irr πA.ker) (θ : Irr πB.ker)
  (X0 : Representation ℂ A V) (Y : Representation ℂ B W)
  (hX : ∀ n : πA.ker, X0.character n.val = χ n)
  (hY : ∀ m : πB.ker, Y.character m.val = θ m)

include hX hY in
/-- The actual normal trace is the prescribed χ times the conjugate of θ. -/
theorem tensor_normal_character_conjugate (x : πA.ker × πB.ker) :
    (tensorRepresentation πA πB X0 Y).character (normalInclusion πA πB x) =
      χ x.1 * star (θ x.2) := by
  rw [tensor_normal_character_of_extensions πA πB χ θ X0 Y hX hY, irr_inv]

/-- The manuscript's pairing, in its displayed order, gives an actual integral
virtual character of degree one on its original common quotient E. -/
theorem tensorMultiplicity_degree_one_of_source_pairing
    (β : VirtualCharacter (Ambient πA πB))
    (hβ : characterInnerProduct
      (fun x : πA.ker × πB.ker => VirtualCharacter.character β (normalInclusion πA πB x))
      (fun x => χ x.1 * star (θ x.2)) = 1) :
    VirtualCharacter.degree (tensorMultiplicity πA πB hA hB χ θ X0 Y hX hY β) = 1 := by
  let : Fintype (πA.ker × πB.ker) := Fintype.ofFinite _
  apply tensorMultiplicity_degree_one
  rw [characterInnerProduct_comm]
  simpa only [irr_inv] using hβ

end Feit.VirtualFiberProduct
