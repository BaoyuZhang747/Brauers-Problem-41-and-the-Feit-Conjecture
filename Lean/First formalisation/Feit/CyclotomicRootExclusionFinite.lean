import Feit.CyclotomicClosure

/-! A finite-dimensional subfield of the concrete cyclotomic closure is
contained in one finite cyclotomic field. This supplies the finite ambient
field used in the canonical extension proof directly from its number-field
hypothesis. No maximal-abelian characterization is used. -/

noncomputable section
namespace Feit

theorem finite_values_in_cyclotomicField {I : Type*} [Fintype I]
    (f : I → ℂ) (hf : ∀ i, f i ∈ cyclotomicClosure) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, f i ∈ cyclotomicField m := by
  classical
  have hfin : ∀ s : Finset I, ∃ m : ℕ, 0 < m ∧ ∀ i ∈ s, f i ∈ cyclotomicField m := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Nat.one_pos, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hia⟩ := mem_cyclotomicClosure_iff.mp (hf i)
      obtain ⟨b, hb, hsb⟩ := ih
      refine ⟨Nat.lcm a b, Nat.lcm_pos ha hb, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact cyclotomicField_le_of_dvd (Nat.dvd_lcm_left a b) hia
      · exact cyclotomicField_le_of_dvd (Nat.dvd_lcm_right a b) (hsb j hj)
  obtain ⟨m, hm, hfm⟩ := hfin Finset.univ
  exact ⟨m, hm, fun i => hfm i (Finset.mem_univ i)⟩

theorem hasCyclotomicConductor_of_finiteDimensional
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) : HasCyclotomicConductor K := by
  classical
  let B := Module.finBasis ℚ K
  obtain ⟨m, hm, hBm⟩ := finite_values_in_cyclotomicField
    (fun i => (B i : ℂ)) (fun i => hK (B i).property)
  refine ⟨m, hm, ?_⟩
  intro x hx
  have he := congrArg (fun y : K => (y : ℂ)) (B.sum_repr (⟨x, hx⟩ : K))
  have he' : (↑(∑ i, (B.repr (⟨x, hx⟩ : K)) i • B i) : ℂ) = x := he
  have hmem : (↑(∑ i, (B.repr (⟨x, hx⟩ : K)) i • B i) : ℂ) ∈ cyclotomicField m := by
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
    exact sum_mem fun i _ => (cyclotomicField m).toSubalgebra.toSubmodule.smul_mem
      ((B.repr (⟨x, hx⟩ : K)) i) (hBm i)
  exact he' ▸ hmem

end Feit
