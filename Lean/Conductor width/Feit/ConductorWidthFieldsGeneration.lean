import Feit.ConductorWidthFieldsCyclic

/-! # Generation by the local groups at squarefree conductor

For squarefree conductor the local groups generate the entire actual Galois
group. The proof uses fixed fields and the least-conductor divisibility test;
it does not assume a direct-product description of the character field.
-/

noncomputable section
namespace Feit.ConductorWidth

theorem cyclotomicField_one : cyclotomicField 1 = ⊥ := by
  apply le_antisymm _ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  change z ^ 1 = 1 at hz
  have hz' : z = 1 := by simpa only [pow_one] using hz
  rw [hz']
  exact one_mem _

theorem conductor_eq_one_iff {E : IntermediateField ℚ ℂ}
    (hE : HasCyclotomicConductor E) : conductor E = 1 ↔ E = ⊥ := by
  constructor
  · intro h
    have hle := le_cyclotomicField_conductor hE
    rw [h, cyclotomicField_one] at hle
    exact le_antisymm hle bot_le
  · rintro rfl
    exact conductor_bot

set_option backward.isDefEq.respectTransparency false in
/-- Any subgroup containing all local groups at a squarefree conductor is
the whole Galois group. This is the manuscript's final odd-conductor step. -/
theorem eq_top_of_contains_localGroups_of_squarefree
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hsq : Squarefree (conductor F)) (H : Subgroup (F ≃ₐ[ℚ] F))
    (hcontains : ∀ p, p.Prime → p ∣ conductor F → localGroup F p ≤ H) : H = ⊤ := by
  letI := field_finiteDimensional hF
  letI := field_isAbelianGalois hF
  let K := IntermediateField.fixedField H
  let E := IntermediateField.lift K
  have hEF : E ≤ F := IntermediateField.lift_le K
  have hE := hF.of_le hEF
  have hremoved (p : ℕ) (hp : p.Prime) (hpc : p ∣ conductor F) :
      E ≤ cyclotomicField (conductor F / p) := by
    intro z hz
    let x : F := ⟨z, hEF hz⟩
    have hx : x ∈ K := (IntermediateField.mem_lift x).1 hz
    apply (mem_localGroup_fixedField hF p x).1
    apply (IntermediateField.mem_fixedField_iff _ x).2
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ x).1 hx σ (hcontains p hp hpc hσ)
  have hcE : conductor E = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpE
    have hpc : p ∣ conductor F := hpE.trans (conductor_dvd_of_field_le hEF hF)
    have hq : 0 < conductor F / p :=
      Nat.div_pos (Nat.le_of_dvd (conductor_pos hF) hpc) hp.pos
    have hpq : p ∣ conductor F / p :=
      hpE.trans (conductor_dvd_cyclotomic_index hq (hremoved p hp hpc))
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp)
      ((Nat.dvd_div_iff_mul_dvd hpc).1 hpq)
  have hEbot : E = ⊥ := (conductor_eq_one_iff hE).1 hcE
  have hKbot : K = ⊥ := by
    apply IntermediateField.lift_injective F
    change IntermediateField.lift K = ⊥ at hEbot
    exact hEbot.trans (IntermediateField.lift_bot ℚ F).symm
  have h := congrArg (fun L : IntermediateField ℚ F => L.fixingSubgroup) hKbot
  change (IntermediateField.fixedField H).fixingSubgroup =
    (⊥ : IntermediateField ℚ F).fixingSubgroup at h
  simpa only [IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_bot] using h

theorem localGroups_generate_of_squarefree
    {F : IntermediateField ℚ ℂ} (hF : HasCyclotomicConductor F)
    (hsq : Squarefree (conductor F)) :
    (⨆ p : {p : ℕ // p.Prime ∧ p ∣ conductor F}, localGroup F p.val) = ⊤ := by
  apply eq_top_of_contains_localGroups_of_squarefree hF hsq
  intro p hp hpc
  exact le_iSup (fun p : {p : ℕ // p.Prime ∧ p ∣ conductor F} => localGroup F p.val)
    ⟨p, hp, hpc⟩

end Feit.ConductorWidth
