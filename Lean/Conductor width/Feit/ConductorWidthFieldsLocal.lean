import Feit.ConductorWidthFields

/-! # Actual local groups for the prime-power conductor tests

`localGroup F p` is the Galois group fixing `F ∩ ℚ_(c/p)` inside `F`,
where `c` is the actual conductor of `F`. Its fixed field and its action on
actual values give the Section 2 detection test. The construction makes no
nontriviality or conductor-detection assumption.
-/

noncomputable section

namespace Feit.ConductorWidth

def primeRemovedField (F : IntermediateField ℚ ℂ) (p : ℕ) :
    IntermediateField ℚ F :=
  IntermediateField.restrict
    (inf_le_left : F ⊓ cyclotomicField (conductor F / p) ≤ F)

def localGroup (F : IntermediateField ℚ ℂ) (p : ℕ) : Subgroup (F ≃ₐ[ℚ] F) :=
  (primeRemovedField F p).fixingSubgroup

theorem localGroup_fixedField {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (p : ℕ) :
    IntermediateField.fixedField (localGroup F p) = primeRemovedField F p := by
  letI := field_finiteDimensional hF
  letI := field_isAbelianGalois hF
  exact IsGalois.fixedField_fixingSubgroup _

set_option backward.isDefEq.respectTransparency false in
theorem lift_localGroup_fixedField {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (p : ℕ) :
    IntermediateField.lift (IntermediateField.fixedField (localGroup F p)) =
      F ⊓ cyclotomicField (conductor F / p) := by
  rw [localGroup_fixedField hF]
  exact IntermediateField.lift_restrict _

theorem mem_localGroup_fixedField {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (p : ℕ) (x : F) :
    x ∈ IntermediateField.fixedField (localGroup F p) ↔
      (x : ℂ) ∈ cyclotomicField (conductor F / p) := by
  rw [localGroup_fixedField hF]
  change x ∈ IntermediateField.restrict _ ↔ _
  rw [IntermediateField.mem_restrict]
  exact and_iff_right x.property

theorem localGroup_ne_bot {F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) {p : ℕ} (hp : p.Prime)
    (hpc : p ∣ conductor F) : localGroup F p ≠ ⊥ := by
  intro hbot
  apply not_le_prime_removed hF hp hpc
  intro x hx
  apply (mem_localGroup_fixedField hF p ⟨x, hx⟩).1
  rw [hbot, IntermediateField.fixedField_bot]
  exact IntermediateField.mem_top

set_option backward.isDefEq.respectTransparency false in
/-- The field containment test is equivalent to pointwise fixedness under
the actual subgroup of the character-field Galois group. -/
theorem localGroup_le_fixingSubgroup_iff {E F : IntermediateField ℚ ℂ}
    (hF : HasCyclotomicConductor F) (hEF : E ≤ F) (p : ℕ) :
    localGroup F p ≤ (IntermediateField.restrict hEF).fixingSubgroup ↔
      E ≤ cyclotomicField (conductor F / p) := by
  rw [← IntermediateField.le_iff_le]
  constructor
  · intro h x hx
    exact (mem_localGroup_fixedField hF p ⟨x, hEF hx⟩).1
      (h ((IntermediateField.mem_restrict hEF _).2 hx))
  · intro h x hx
    exact (mem_localGroup_fixedField hF p x).2
      (h ((IntermediateField.mem_restrict hEF x).1 hx))

theorem full_prime_power_iff_localGroup_not_le
    {E F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hEF : E ≤ F) {p : ℕ} (hp : p.Prime) (hpc : p ∣ conductor F) :
    p ^ (conductor F).factorization p ∣ conductor E ↔
      ¬ localGroup F p ≤ (IntermediateField.restrict hEF).fixingSubgroup := by
  rw [full_prime_power_iff_not_le hF hEF hp hpc,
    localGroup_le_fixingSubgroup_iff hF hEF]

/-- A single value detects the full prime power precisely when some actual
local automorphism moves that value. -/
theorem value_full_prime_power_iff_moved
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (x : F) {p : ℕ} (hp : p.Prime) (hpc : p ∣ conductor F) :
    p ^ (conductor F).factorization p ∣
        conductor (IntermediateField.adjoin ℚ {(x : ℂ)}) ↔
      ∃ σ ∈ localGroup F p, σ x ≠ x := by
  have hEF : IntermediateField.adjoin ℚ {(x : ℂ)} ≤ F :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.property)
  rw [full_prime_power_iff_not_le hF hEF hp hpc,
    IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  change (¬ (x : ℂ) ∈ cyclotomicField (conductor F / p)) ↔ _
  rw [← mem_localGroup_fixedField hF p x, IntermediateField.mem_fixedField_iff]
  simp only [not_forall, exists_prop]

end Feit.ConductorWidth
