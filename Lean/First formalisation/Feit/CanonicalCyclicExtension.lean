import Feit.CanonicalExtensionTorsor
import Feit.ExtensionGaloisCocycleAction
import Feit.CyclicExtensionTorsor
import Feit.CyclotomicPrimaryActionNumberField
import Feit.CanonicalExtensionNumberField

/-!
# The canonical cyclic extension over a number field

This is the actual character-extension statement of
`exc:canonical-cyclic-extension`. Cyclic extension existence, its quotient-line
torsor, the Galois cocycle, primary automorphisms, CRT correction and value-field
containment are derived. The published Brauer realization input needed for
the coefficient action remains explicit.
-/

noncomputable section
open scoped IsMulCommutative
namespace Feit.CanonicalCyclicExtension

/-- A concrete primitive root inside the actual cyclotomic closure. -/
def primitiveRoot (m : ℕ) [NeZero m] : cyclotomicClosure :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / m),
    cyclotomicField_le_closure (NeZero.pos m)
      (mem_cyclotomicField_of_pow_eq_one (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).pow_eq_one)⟩

theorem primitiveRoot_isPrimitive (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (primitiveRoot m) m :=
  (Complex.isPrimitiveRoot_exp m (NeZero.ne m)).of_map_of_injective
    (f := cyclotomicClosure.subtype) Subtype.val_injective

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)

set_option linter.style.haveILetI false in
/-- All internal torsor and root-action hypotheses have been discharged;
the unique point is an actual ordinary character extension. -/
theorem exists_unique_fixed (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hexclude : ∀ p : ℕ, p.Prime → p ∣ Nat.card (A ⧸ N) →
      ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    ∃! X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ h σ X = X := by
  letI : Nonempty (CharacterExtensions N θ) :=
    CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  letI : IsMulCommutative (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
    cyclotomicClosure_isAbelianGalois.toIsMulCommutative
  letI : CommGroup (IntermediateField.restrict hK).fixingSubgroup :=
    { toGroup := inferInstance
      mul_comm σ τ := Subtype.ext
        (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
          cyclotomicClosure_isAbelianGalois.toIsMulCommutative σ.val τ.val) }
  have hζ := primitiveRoot_isPrimitive (Nat.card (A ⧸ N))
  exact CanonicalExtensionTorsor.exists_unique_fixed (Nat.card_pos.ne')
    (ExtensionGaloisCocycleAction.lineAction N K hK)
    (ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ h)
    CyclicLineCoordinates.coordinates
    (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ)
    (by
      intro σ ℓ X
      exact ExtensionGaloisCocycleAction.compatible N θ K hK hθ h σ ℓ X)
    (by
      intro σ ℓ
      change (CyclicLineCoordinates.coordinates
        (LinearCharacterGalois.coefficient σ.val ℓ)).toAdd =
        (hζ.autToPow ℚ σ.val : ZMod (Nat.card (A ⧸ N))) *
          (CyclicLineCoordinates.coordinates ℓ).toAdd
      exact CyclicLineCoordinates.coordinates_coefficient hζ σ.val ℓ)
    (CyclotomicClosureRootExclusion.primary_units_of_numberField Nat.card_pos K hK hζ hexclude)

omit [IsCyclic (A ⧸ N)] in
/-- Literal value-field containment follows from the constructed fixedness. -/
theorem field_le_of_fixed (h : BrauerRealisationInput A)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (X : CharacterExtensions N θ)
    (hfixed : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ExtensionGaloisCocycleAction.extensionAction N θ K hK hθ h σ X = X) :
    X.val.field ≤ K := by
  have hX : X.val.field ≤ cyclotomicClosure := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor.le_closure
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed
    (X.val : A → ℂ) K hK hX
  intro σ a
  have he : Irr.galoisConjugate h σ.val X.val = X.val :=
    congrArg Subtype.val (hfixed σ)
  have hv := (X.val.fixes_field_iff_fixes_closureValue σ.val).mp
    ((Irr.galoisConjugate_eq_self_iff h σ.val X.val).mp he) a
  have hc : characterInField (X.val : A → ℂ) hX a = X.val.closureValue a := by
    apply Subtype.ext
    exact (Irr.closureValue_coe X.val a).symm
  rw [hc]
  exact hv

/-- The source's unique K-valued extension of an invariant irreducible
character over a cyclic quotient. No extension, cocycle, primary-unit or
field-fixedness conclusion is an input. -/
theorem exists_unique (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hexclude : ∀ p : ℕ, p.Prime → p ∣ Nat.card (A ⧸ N) →
      ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    ∃! X : CharacterExtensions N θ, X.val.field ≤ K := by
  obtain ⟨X, hX, huniq⟩ := exists_unique_fixed N θ h hinv K hK hθ hexclude
  refine ⟨X, field_le_of_fixed N θ h K hK hθ X hX, ?_⟩
  intro Y hY
  apply huniq
  intro σ
  apply Subtype.ext
  apply (Irr.galoisConjugate_eq_self_iff h σ.val Y.val).mpr
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property x
    ((IntermediateField.mem_restrict hK x).mpr (hY hx))

end Feit.CanonicalCyclicExtension
