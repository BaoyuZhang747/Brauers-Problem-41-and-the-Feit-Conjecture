import Feit.CyclotomicMatchedPairs
import Feit.LinearCharacters

/-!
# The ordinary-character Galois compositum step

This module applies the checked finite-ambient argument to actual ordinary
characters. Their cyclotomic conductors provide a common finite ambient field
automatically. A positive integral multiple on restriction proves containment
of the lower normal-character field, hence the required full-stabilizer
condition. Only the relative coefficient-fixedness equivalence remains a
hypothesis, as supplied by the intermediate Clifford argument in
`red:fixedness`; no compositum conclusion is an input.

This does not prove that a matched pair supplies that relative equivalence,
or construct the Clifford correspondence in `red:compositum`.
-/

noncomputable section

namespace Feit

universe u

/-- The ordinary value field, viewed inside a containing field, is generated
by the same values with their membership proofs attached. -/
theorem restrict_characterField_eq_adjoin_characterInField
    {G : Type*} (χ : G → ℂ) {E : IntermediateField ℚ ℂ}
    (hχ : characterField χ ≤ E) :
    IntermediateField.restrict hχ =
      IntermediateField.adjoin ℚ (Set.range (characterInField χ hχ)) := by
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_restrict]
  exact (lift_adjoin_characterInField χ hχ).symm

/-- Fixing a complex value field in the closure is equivalent to fixing each
of its values there; no extension to an automorphism of all complex numbers is used. -/
theorem fixes_characterFieldInClosure_iff {G : Type*} (χ : G → ℂ)
    (hχ : characterField χ ≤ cyclotomicClosure)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    FixesFieldInCyclotomicClosure (characterField χ) σ ↔
      ∀ g, σ (characterInField χ hχ g) = characterInField χ hχ g := by
  rw [fixesFieldInCyclotomicClosure_iff hχ σ,
    restrict_characterField_eq_adjoin_characterInField χ hχ]
  exact fixes_adjoin_range_iff (characterInField χ hχ) σ

namespace OrdinaryIrreducibleCharacter

variable {G H N : Type u} [Group G] [Group H] [Group N]
  [Finite G] [Finite H] [Finite N]

/-- The actual ordinary character values in the concrete cyclotomic closure.
Their membership follows from the proved finite-group character theorem. -/
def closureCharacter (χ : OrdinaryIrreducibleCharacter G) : G → cyclotomicClosure :=
  characterInField χ.character χ.hasCyclotomicConductor.le_closure

@[simp]
theorem closureCharacter_coe (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    (χ.closureCharacter g : ℂ) = χ.character g := rfl

theorem fixes_field_iff_fixes_closureCharacter (χ : OrdinaryIrreducibleCharacter G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    FixesFieldInCyclotomicClosure χ.field σ ↔
      ∀ g, σ (χ.closureCharacter g) = χ.closureCharacter g :=
  fixes_characterFieldInClosure_iff χ.character χ.hasCyclotomicConductor.le_closure σ

/-- A nonzero integral multiplicity on restriction gives the lower
normal-character field containment needed by the full stabilizer argument. -/
theorem field_le_of_homogeneous_restriction
    (ψ : OrdinaryIrreducibleCharacter H) (α : OrdinaryIrreducibleCharacter N)
    (ι : N → H) {e : ℕ} (he : 0 < e)
    (restriction : ∀ n, ψ.character (ι n) = (e : ℂ) * α.character n) :
    α.field ≤ ψ.field := by
  apply characterField_le_of_homogeneous_restriction
    ψ.character α.character ι (q := (e : ℚ))
  · exact Nat.cast_ne_zero.mpr he.ne'
  · simpa using restriction

/-- The ordinary-character compositum theorem with automatic finite ambient
field selection. Containment supplies the full stabilizer condition; the
relative fixedness equivalence is the only Galois-action premise. -/
theorem field_compositum_of_relative_fixedness
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (α : OrdinaryIrreducibleCharacter N) (hαψ : α.field ≤ ψ.field)
    (relative : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure α.field σ →
      ((∀ g, σ (χ.closureCharacter g) = χ.closureCharacter g) ↔
        ∀ h, σ (ψ.closureCharacter h) = ψ.closureCharacter h)) :
    ψ.field = α.field ⊔ χ.field := by
  obtain ⟨m, hm, hχψ, hα⟩ := exists_common_cyclotomicField
    (χ.hasCyclotomicConductor.sup ψ.hasCyclotomicConductor) α.hasCyclotomicConductor
  have hχ : χ.field ≤ cyclotomicField m := le_sup_left.trans hχψ
  have hψ : ψ.field ≤ cyclotomicField m := le_sup_right.trans hχψ
  apply characterField_eq_sup_of_closure_fixedness
    χ.character ψ.character α.character hm hχ hψ hα
  · intro σ hψfix
    have hψfield : FixesFieldInCyclotomicClosure ψ.field σ :=
      (ψ.fixes_field_iff_fixes_closureCharacter σ).mpr hψfix
    have hαfield : FixesFieldInCyclotomicClosure α.field σ :=
      fun x hx => hψfield x (hαψ hx)
    exact (α.fixes_field_iff_fixes_closureCharacter σ).mp hαfield
  · intro σ hαfix
    have hαfield : FixesFieldInCyclotomicClosure α.field σ :=
      (α.fixes_field_iff_fixes_closureCharacter σ).mpr hαfix
    exact (relative σ hαfield).symm

/-- The source-shaped last step of `red:compositum`: a genuine homogeneous
restriction and the relative fixedness equivalence imply literal equality of
ordinary complex value fields. No ambient index or field-containment premise
needs to be supplied. The Clifford-theory derivation of `relative` is separate. -/
theorem field_compositum_of_homogeneous_restriction
    (χ : OrdinaryIrreducibleCharacter G) (ψ : OrdinaryIrreducibleCharacter H)
    (α : OrdinaryIrreducibleCharacter N) (ι : N → H) {e : ℕ} (he : 0 < e)
    (restriction : ∀ n, ψ.character (ι n) = (e : ℂ) * α.character n)
    (relative : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure α.field σ →
      ((∀ g, σ (χ.closureCharacter g) = χ.closureCharacter g) ↔
        ∀ h, σ (ψ.closureCharacter h) = ψ.closureCharacter h)) :
    ψ.field = α.field ⊔ χ.field :=
  field_compositum_of_relative_fixedness χ ψ α
    (field_le_of_homogeneous_restriction ψ α ι he restriction) relative

end OrdinaryIrreducibleCharacter

end Feit
