import Feit.CanonicalExtensionClosureField
import Feit.CyclotomicRootExclusionFinite

/-! Coefficient fixedness gives the field conclusion of the canonical cyclic
extension with no supplied common finite ambient field. -/

noncomputable section
namespace Feit.CanonicalExtensionField

theorem characterField_le_of_conductors_fixed {X : Type*} (f : X → ℂ)
    (K : IntermediateField ℚ ℂ) (hK : HasCyclotomicConductor K)
    (hf : HasCyclotomicConductor (characterField f))
    (hfix : ∀ τ : (IntermediateField.restrict hK.le_closure).fixingSubgroup, ∀ x,
      τ.val (characterInField f hf.le_closure x) = characterInField f hf.le_closure x) :
    characterField f ≤ K := by
  obtain ⟨a, ha, hKa⟩ := hK
  obtain ⟨b, hb, hfb⟩ := hf
  exact characterField_le_of_closure_fixed f K (Nat.lcm_pos ha hb)
    (hKa.trans (cyclotomicField_le_of_dvd (Nat.dvd_lcm_left a b)))
    (hfb.trans (cyclotomicField_le_of_dvd (Nat.dvd_lcm_right a b))) hfix

/-- For finite-domain values in the closure and a number field K inside
the closure, all coefficient automorphisms fixing K suffice. -/
theorem characterField_le_of_numberField_fixed {X : Type*} [Finite X]
    (f : X → ℂ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hf : characterField f ≤ cyclotomicClosure)
    (hfix : ∀ τ : (IntermediateField.restrict hK).fixingSubgroup, ∀ x,
      τ.val (characterInField f hf x) = characterInField f hf x) :
    characterField f ≤ K := by
  let := Fintype.ofFinite X
  obtain ⟨m, hm, hfm⟩ := finite_values_in_cyclotomicField f
    (fun x => hf (mem_characterField f x))
  have hfc : HasCyclotomicConductor (characterField f) :=
    ⟨m, hm, characterField_le_iff.mpr hfm⟩
  exact characterField_le_of_conductors_fixed f K
    (hasCyclotomicConductor_of_finiteDimensional K hK) hfc hfix

/-- The same criterion stated directly on the subtype of each supplied
closure value, suitable for the actual Galois action on characters. -/
theorem characterField_le_iff_numberField_values_fixed {X : Type*} [Finite X]
    (f : X → ℂ) (hf : ∀ x, f x ∈ cyclotomicClosure)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) :
    characterField f ≤ K ↔
      ∀ τ : (IntermediateField.restrict hK).fixingSubgroup, ∀ x,
        τ.val (⟨f x, hf x⟩ : cyclotomicClosure) = ⟨f x, hf x⟩ := by
  constructor
  · intro h τ x
    exact (IntermediateField.mem_fixingSubgroup_iff
      (IntermediateField.restrict hK) τ.val).mp τ.property _
        ((IntermediateField.mem_restrict hK _).mpr (h (mem_characterField f x)))
  · intro h
    exact characterField_le_of_numberField_fixed f K hK (characterField_le_iff.mpr hf) h

/-- The actual restriction already forces the reverse field inclusion. -/
theorem characterField_eq_of_restriction_numberField_fixed {X Y : Type*} [Finite X]
    (f : X → ℂ) (g : Y → ℂ) [FiniteDimensional ℚ (characterField g)]
    (ι : Y → X) (hres : ∀ y, f (ι y) = g y)
    (hg : characterField g ≤ cyclotomicClosure) (hf : characterField f ≤ cyclotomicClosure)
    (hfix : ∀ τ : (IntermediateField.restrict hg).fixingSubgroup, ∀ x,
      τ.val (characterInField f hf x) = characterInField f hf x) :
    characterField f = characterField g := by
  apply le_antisymm (characterField_le_of_numberField_fixed f (characterField g) hg hf hfix)
  rw [← show f ∘ ι = g from funext hres]
  exact characterField_comp_le f ι

end Feit.CanonicalExtensionField
