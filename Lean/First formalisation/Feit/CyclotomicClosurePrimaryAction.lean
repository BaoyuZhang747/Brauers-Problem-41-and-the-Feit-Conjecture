import Feit.CyclotomicClosureRootExclusion

/-! The primary unit condition for reductions of one actual full cyclic
coefficient action. All roots and automorphisms live in the cyclotomic closure. -/

noncomputable section
namespace Feit.CyclotomicPrimaryAction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem primitive_divisor_power {m n : ℕ} (hm : 0 < m) (hn : n ∣ m)
    {ζ : E} (hζ : IsPrimitiveRoot ζ m) : IsPrimitiveRoot (ζ ^ (m / n)) n := by
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hm.ne' (zero_dvd_iff.mp hn)
  have hd0 : m / n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hn) (Nat.pos_of_ne_zero hn0)).ne'
  have h := hζ.pow_of_dvd hd0 (Nat.div_dvd_of_dvd hn)
  simpa only [Nat.div_div_self hn hm.ne'] using h

end Feit.CyclotomicPrimaryAction

namespace Feit.CyclotomicClosureRootExclusion

/-- For every primary divisor of the cyclic order, reduction of the same
full coefficient action has an element whose difference from one is a unit.
Exact divisibility by the prime power is unnecessary; divisibility suffices. -/
theorem exists_unit_primary_reduction {m M p b : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hp : p.Prime) (hpm : p ^ (b + 1) ∣ m)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField M)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ m)
    (hζΩ : (ζ : ℂ) ∈ cyclotomicField M)
    (hexclude : ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero m := ⟨hm.ne'⟩
    ∃ τ : (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hM))).fixingSubgroup,
      IsUnit (((ZMod.unitsMap hpm) (CyclotomicPrimaryAction.action
        (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hM))) hζ τ) :
          ZMod (p ^ (b + 1))) - 1) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let η : cyclotomicClosure := ζ ^ (m / (p ^ (b + 1)))
  have hη : IsPrimitiveRoot η (p ^ (b + 1)) :=
    CyclotomicPrimaryAction.primitive_divisor_power hm hpm hζ
  have hηΩ : (η : ℂ) ∈ cyclotomicField M := by
    change (ζ : ℂ) ^ (m / (p ^ (b + 1))) ∈ cyclotomicField M
    exact (cyclotomicField M).pow_mem hζΩ (m / (p ^ (b + 1)))
  obtain ⟨τ, hτ⟩ := exists_unit_action hp hM K hK hη hηΩ hexclude
  refine ⟨τ, ?_⟩
  have hc := congrArg (fun f => f τ) (CyclotomicPrimaryAction.action_power_compatibility
    (IntermediateField.restrict (hK.trans (cyclotomicField_le_closure hM)))
    hpm hζ hη (m / (p ^ (b + 1))) rfl)
  change (ZMod.unitsMap hpm) (CyclotomicPrimaryAction.action _ hζ τ) =
    CyclotomicPrimaryAction.action _ hη τ at hc
  exact hc ▸ hτ

end Feit.CyclotomicClosureRootExclusion
