import Feit.FinitePositiveConeMinimalR17

/-! Minimum finite generators are extreme for actual nonnegative
combinations. The positive functional prevents cancellation around a ray. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePositiveConeExtremeR17
open FinitePositiveConeGeneratorsR17 FinitePositiveConeMinimalR17 PositiveExtremeRayR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem minimal_generator_extreme {S T : Finset V} (hTS : T ⊆ S)
    (hgen : Generates S T)
    (hmin : ∀ U : Finset V, U ⊆ S → Generates S U → T.card ≤ U.card)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ x ∈ S, 0 < f x) {t : V} (ht : t ∈ T) :
    ExtremePositiveRay (S : Set V) t := by
  refine ⟨hTS ht, ?_⟩
  intro n v c hv hc hsum i hci
  have hrepresent : ∀ j : Fin n, NonnegativeCombination T (v j) :=
    fun j => hgen (v j) (hv j)
  choose d hd hdsum using hrepresent
  have hcolnonneg : ∀ u ∈ T, 0 ≤ ∑ j, c j * d j u := by
    intro u hu
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hd j u hu))
  have hcolsum : (∑ u ∈ T, (∑ j, c j * d j u) • u) = t := by
    calc
      (∑ u ∈ T, (∑ j, c j * d j u) • u) =
          ∑ u ∈ T, ∑ j, c j • (d j u • u) := by
        simp only [Finset.sum_smul, mul_smul]
      _ = ∑ j, ∑ u ∈ T, c j • (d j u • u) := Finset.sum_comm
      _ = ∑ j, c j • v j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.smul_sum, hdsum j]
      _ = t := hsum
  have hcolzero := coefficient_off_eq_zero hTS hgen hmin f hf ht
    (fun u => ∑ j, c j * d j u) hcolnonneg hcolsum
  have hdizero : ∀ u ∈ T.erase t, d i u = 0 := by
    intro u hu
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ c j * d j u :=
      fun j _ => mul_nonneg (hc j) (hd j u (Finset.mem_of_mem_erase hu))
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (hcolzero u hu) i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hprod).resolve_left hci.ne'
  have hvi : v i = d i t • t := by
    have he := Finset.sum_erase_add T (fun u => d i u • u) ht
    rw [hdsum i] at he
    have hz : (∑ u ∈ T.erase t, d i u • u) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [hdizero u hu, zero_smul]
    rw [hz, zero_add] at he
    exact he.symm
  have hpos := hf (v i) (hv i)
  have htpos := hf t (hTS ht)
  have he := congrArg f hvi
  simp only [map_smul, smul_eq_mul] at he
  refine ⟨d i t, ?_, hvi⟩
  nlinarith

theorem minimal_ray_distinct {S T : Finset V} (hTS : T ⊆ S)
    (hgen : Generates S T)
    (hmin : ∀ U : Finset V, U ⊆ S → Generates S U → T.card ≤ U.card)
    {q r : V} (hq : q ∈ T) (hr : r ∈ T)
    (s : ℚ) (hs : 0 < s) (h : r = s • q) : r = q := by
  by_contra hne
  apply not_replace hTS hgen hmin hr
  have hqerase : q ∈ T.erase r := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  refine ⟨fun u => if u = q then s else 0, ?_, ?_⟩
  · intro u hu
    change 0 ≤ (if u = q then s else 0)
    split_ifs <;> positivity
  · rw [Finset.sum_eq_single q]
    · simpa using h.symm
    · intro u hu hne'
      simp [hne']
    · exact fun hn => (hn hqerase).elim

theorem exists_extreme_generators (S : Finset V) (f : V →ₗ[ℚ] ℚ)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ T : Finset V, T ⊆ S ∧ Generates S T ∧
      (∀ t ∈ T, ExtremePositiveRay (S : Set V) t) ∧
      (∀ q ∈ T, ∀ r ∈ T, ∀ s : ℚ, 0 < s → r = s • q → r = q) := by
  obtain ⟨T, hTS, hgen, hmin⟩ := exists_minimal_generators S
  exact ⟨T, hTS, hgen,
    fun t ht => minimal_generator_extreme hTS hgen hmin f hf ht,
    fun q hq r hr s hs he => minimal_ray_distinct hTS hgen hmin hq hr s hs he⟩

end Feit.FinitePositiveConeExtremeR17
