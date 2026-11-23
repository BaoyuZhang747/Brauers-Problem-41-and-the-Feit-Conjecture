import Feit.CyclotomicPrimaryActionCompatibility
import Feit.CyclotomicClosure

/-!
# Lift the finite root-exclusion witness to the actual cyclotomic closure

An individual finite automorphism is extended to the closure, and its action
on the containing field proves that the extension fixes K. No homomorphic
choice of lifts is asserted or required. This matches the coefficient group
used by the actual ordinary-character Galois action.
-/

noncomputable section
namespace Feit.CyclotomicClosureRootExclusion

/-- A relative automorphism of the finite cyclotomic ambient extends to an
actual closure automorphism still fixing the prescribed K. -/
theorem exists_relative_extension (K : IntermediateField ℚ ℂ)
    {m : ℕ} (hm : 0 < m) (hK : K ≤ cyclotomicField m)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    ∃ τ : (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hm))).fixingSubgroup,
      ∀ x : cyclotomicField m,
        τ.val (IntermediateField.inclusion (cyclotomicField_le_closure hm) x) =
          IntermediateField.inclusion (cyclotomicField_le_closure hm) (σ.val x) := by
  obtain ⟨τ, hext⟩ := exists_cyclotomicClosure_automorphism_extension
    (cyclotomicField_le_closure hm) σ.val
  have hτ : τ ∈ (IntermediateField.restrict
      (hK.trans (cyclotomicField_le_closure hm))).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff
      (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hm))) τ).mpr
    intro x hx
    have hxK : (x : ℂ) ∈ K := (IntermediateField.mem_restrict _ x).mp hx
    let y : cyclotomicField m := ⟨x, hK hxK⟩
    have hσy := (IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property y
      ((IntermediateField.mem_restrict hK y).mpr hxK)
    exact (hext y).trans (congrArg
      (IntermediateField.inclusion (cyclotomicField_le_closure hm)) hσy)
  exact ⟨⟨τ, hτ⟩, hext⟩

/-- The source's excluded primitive p-th roots give an actual closure
coefficient automorphism with invertible primary action minus one. -/
theorem exists_unit_action {p b m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField m)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (p ^ (b + 1)))
    (hζΩ : (ζ : ℂ) ∈ cyclotomicField m)
    (hexclude : ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ τ : (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hm))).fixingSubgroup,
      IsUnit ((CyclotomicPrimaryAction.action
        (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hm))) hζ τ :
          ZMod (p ^ (b + 1))) - 1) := by
  let : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let z : cyclotomicField m := ⟨ζ, hζΩ⟩
  have hz : IsPrimitiveRoot z (p ^ (b + 1)) :=
    hζ.of_map_of_injective (f := IntermediateField.inclusion (cyclotomicField_le_closure hm))
      (IntermediateField.inclusion (cyclotomicField_le_closure hm)).injective
  have hpζ : IsPrimitiveRoot ((z ^ (p ^ b) : cyclotomicField m) : ℂ) p :=
    (CyclotomicPrimaryAction.primitive_prime_power hp hz).map_of_injective
      (f := (cyclotomicField m).subtype) Subtype.val_injective
  obtain ⟨σ, hσ⟩ := CyclotomicRootExclusion.exists_moving_cyclotomic_automorphism
    K hm hK (hexclude _ hpζ)
  obtain ⟨τ, hext⟩ := exists_relative_extension K hm hK σ
  refine ⟨τ, CyclotomicPrimaryAction.isUnit_action_sub_one_of_moving hp _ hζ τ ?_⟩
  intro hfix
  apply hσ
  apply (IntermediateField.inclusion (cyclotomicField_le_closure hm)).injective
  exact (hext (z ^ (p ^ b))).symm.trans hfix

end Feit.CyclotomicClosureRootExclusion
