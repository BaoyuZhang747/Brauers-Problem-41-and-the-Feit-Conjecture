import Feit.ExtensionGaloisActions
import Feit.ExtensionGaloisCocycle
import Feit.CyclicLineCoordinates

/-! The actual fixing-field subgroup acts on the fibre of ordinary
extensions, compatibly with the literal quotient-character action. This
supplies the group action, not a chosen list of automorphism lifts. -/

noncomputable section
namespace Feit.ExtensionGaloisCocycleAction

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (θ : Irr N)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hθ : θ.field ≤ K)

include hθ in
omit [Finite A] [N.Normal] in
/-- Fixing the prescribed field also fixes the actual restricted character. -/
theorem fixes_theta (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    FixesFieldInCyclotomicClosure θ.field σ.val := by
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property x
    ((IntermediateField.mem_restrict hK x).mpr (hθ hx))

/-- The literal coefficient action on quotient lines. -/
def lineAction : (IntermediateField.restrict hK).fixingSubgroup →*
    MulAut (A ⧸ N →* ℂˣ) :=
  LinearCharacterGalois.coefficientAction.comp
    (IntermediateField.restrict hK).fixingSubgroup.subtype

/-- Actual Galois permutations of the character-extension fibre. -/
def extensionAction (h : BrauerRealisationInput A) :
    (IntermediateField.restrict hK).fixingSubgroup →*
      Equiv.Perm (CharacterExtensions N θ) where
  toFun σ := CharacterExtensions.galoisEquiv N θ h σ.val (fixes_theta N θ K hK hθ σ)
  map_one' := by
    apply Equiv.ext
    intro X
    apply Subtype.ext
    exact Irr.galoisConjugate_one h X.val
  map_mul' σ τ := by
    apply Equiv.ext
    intro X
    apply Subtype.ext
    exact Irr.galoisConjugate_mul h σ.val τ.val X.val

theorem compatible (h : BrauerRealisationInput A) :
    ∀ (σ : (IntermediateField.restrict hK).fixingSubgroup)
      (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ),
    extensionAction N θ K hK hθ h σ (ℓ • X) =
      lineAction N K hK σ ℓ • extensionAction N θ K hK hθ h σ X := by
  intro σ ℓ X
  exact CharacterExtensions.galois_smul N θ h σ.val (fixes_theta N θ K hK hθ σ) ℓ X

/-- For a cyclic quotient the actual coefficient action is scalar in
the derived character coordinates. -/
theorem scalar_compatibility [IsCyclic (A ⧸ N)]
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (Nat.card (A ⧸ N)))
    (σ : (IntermediateField.restrict hK).fixingSubgroup) (ℓ : A ⧸ N →* ℂˣ) :
    letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
    (CyclicLineCoordinates.coordinates (lineAction N K hK σ ℓ)).toAdd =
      (hζ.autToPow ℚ σ.val : ZMod (Nat.card (A ⧸ N))) *
        (CyclicLineCoordinates.coordinates ℓ).toAdd := by
  let : CommGroup (A ⧸ N) := IsCyclic.commGroup
  exact CyclicLineCoordinates.coordinates_coefficient hζ σ.val ℓ

end Feit.ExtensionGaloisCocycleAction
