import Feit.CyclotomicClosurePrimaryAction
import Feit.CyclotomicRootExclusionFinite
import Feit.ScalarCocyclePrimaryCRT

/-! The primary unit hypothesis of the actual cyclic-extension cocycle is
derived from the manuscript's number-field root-exclusion hypothesis.
The finite cyclotomic ambient field is chosen internally. Every projection
belongs to one fixed exponent action on one primitive root. -/

noncomputable section
namespace Feit.CyclotomicClosureRootExclusion

theorem exists_unit_reduction_of_conductor {m p r : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hr : 0 < r) (hpm : p ^ r ∣ m)
    (K : IntermediateField ℚ ℂ) (hK : HasCyclotomicConductor K)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ m)
    (hexclude : ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero m := ⟨hm.ne'⟩
    ∃ τ : (IntermediateField.restrict hK.le_closure).fixingSubgroup,
      IsUnit (((ZMod.unitsMap hpm) (CyclotomicPrimaryAction.action
        (IntermediateField.restrict hK.le_closure) hζ τ) : ZMod (p ^ r)) - 1) := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨a, ha, hKa⟩ := hK
  have hM : 0 < Nat.lcm a m := Nat.lcm_pos ha hm
  have hKM : K ≤ cyclotomicField (Nat.lcm a m) :=
    hKa.trans (cyclotomicField_le_of_dvd (Nat.dvd_lcm_left a m))
  have hζm : (ζ : ℂ) ∈ cyclotomicField m := by
    apply mem_cyclotomicField_of_pow_eq_one
    exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) hζ.pow_eq_one
  exact exists_unit_primary_reduction hm hM hp hpm K hKM hζ
    (cyclotomicField_le_of_dvd (Nat.dvd_lcm_right a m) hζm) hexclude

/-- Exactly the primary hypothesis consumed by the proved full CRT cocycle
theorem. The only field assumptions are finite dimension, containment in
the concrete closure, and exclusion of primitive roots for primes dividing m. -/
theorem primary_units_of_numberField {m : ℕ} (hm : 0 < m)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ m)
    (hexclude : ∀ p : ℕ, p.Prime → p ∣ m →
      ∀ x : ℂ, IsPrimitiveRoot x p → x ∉ K) :
    letI : NeZero m := ⟨hm.ne'⟩
    ∀ p : m.primeFactors,
      ∃ τ : (IntermediateField.restrict hK).fixingSubgroup,
        IsUnit (ScalarCocycle.primaryReduction m p
          (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ τ : ZMod m) - 1) := by
  let : NeZero m := ⟨hm.ne'⟩
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpd := Nat.dvd_of_mem_primeFactors p.property
  have hr := hp.factorization_pos_of_dvd hm.ne' hpd
  obtain ⟨τ, hτ⟩ := exists_unit_reduction_of_conductor hm hp hr (Nat.ordProj_dvd m p)
    K (hasCyclotomicConductor_of_finiteDimensional K hK) hζ (hexclude p hp hpd)
  exact ⟨τ, hτ⟩

end Feit.CyclotomicClosureRootExclusion
