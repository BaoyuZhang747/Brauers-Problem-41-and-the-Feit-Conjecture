import Feit.FinitePositiveConeGeneratorsR17

/-! A positive functional makes every nontrivial self-expression of a
minimum generator removable. This is the actual finite elimination argument. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePositiveConeMinimalR17
open FinitePositiveConeGeneratorsR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem not_replace {S T : Finset V} (hTS : T ⊆ S) (hgen : Generates S T)
    (hmin : ∀ U : Finset V, U ⊆ S → Generates S U → T.card ≤ U.card)
    {t : V} (ht : t ∈ T) : ¬ NonnegativeCombination (T.erase t) t := by
  intro hreplace
  have hsmall := hmin (T.erase t)
    (fun _ hv => hTS (Finset.mem_of_mem_erase hv))
    (erase_generator hgen t ht hreplace)
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem ht)) hsmall

theorem coefficient_off_eq_zero {S T : Finset V} (hTS : T ⊆ S)
    (hgen : Generates S T)
    (hmin : ∀ U : Finset V, U ⊆ S → Generates S U → T.card ≤ U.card)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ x ∈ S, 0 < f x)
    {t : V} (ht : t ∈ T) (d : V → ℚ) (hd : ∀ v ∈ T, 0 ≤ d v)
    (hsum : (∑ v ∈ T, d v • v) = t) :
    ∀ u ∈ T.erase t, d u = 0 := by
  intro u hu
  by_contra hdu
  have hdupos : 0 < d u := lt_of_le_of_ne
    (hd u (Finset.mem_of_mem_erase hu)) (Ne.symm hdu)
  have htpos := hf t (hTS ht)
  have hnonneg : ∀ v ∈ T.erase t, 0 ≤ d v * f v := by
    intro v hv
    have hvT := Finset.mem_of_mem_erase hv
    exact mul_nonneg (hd v hvT) (hf v (hTS hvT)).le
  have hrestpos : 0 < ∑ v ∈ T.erase t, d v * f v :=
    (Finset.sum_pos_iff_of_nonneg hnonneg).mpr
      ⟨u, hu, mul_pos hdupos (hf u (hTS (Finset.mem_of_mem_erase hu)))⟩
  have hsplit : (∑ v ∈ T.erase t, d v • v) + d t • t = t :=
    (Finset.sum_erase_add T (fun v => d v • v) ht).trans hsum
  have hscalar := congrArg f hsplit
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at hscalar
  have hdt : d t < 1 := by nlinarith
  have hone : 0 < 1 - d t := sub_pos.mpr hdt
  have hrest : (∑ v ∈ T.erase t, d v • v) = (1 - d t) • t := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq hsplit
  apply not_replace hTS hgen hmin ht
  refine ⟨fun v => (1 - d t)⁻¹ * d v, ?_, ?_⟩
  · intro v hv
    exact mul_nonneg (inv_pos.mpr hone).le (hd v (Finset.mem_of_mem_erase hv))
  · simp only [mul_smul, ← Finset.smul_sum]
    rw [hrest, smul_smul, inv_mul_cancel₀ hone.ne', one_smul]

end Feit.FinitePositiveConeMinimalR17
