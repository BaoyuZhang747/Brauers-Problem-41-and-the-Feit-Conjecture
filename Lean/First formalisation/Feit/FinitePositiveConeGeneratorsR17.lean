import Feit.PositiveExtremeRayR17

/-! Finite nonnegative combinations and a minimum generating subset.
The replacement lemma is the exact finite elimination step used to derive
extreme-ray generation; no extremality or generation conclusion is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePositiveConeGeneratorsR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def NonnegativeCombination (S : Finset V) (x : V) : Prop :=
  ∃ c : V → ℚ, (∀ v ∈ S, 0 ≤ c v) ∧ (∑ v ∈ S, c v • v) = x

def Generates (S T : Finset V) : Prop :=
  ∀ x ∈ S, NonnegativeCombination T x

theorem self_combination (S : Finset V) (x : V) (hx : x ∈ S) :
    NonnegativeCombination S x := by
  refine ⟨fun v => if v = x then 1 else 0, ?_, ?_⟩
  · intro v hv
    change 0 ≤ (if v = x then (1 : ℚ) else 0)
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_single x]
    · simp
    · intro v hv hne
      simp [hne]
    · exact fun h => (h hx).elim

theorem generates_self (S : Finset V) : Generates S S :=
  fun x hx => self_combination S x hx

theorem erase_generator {S T : Finset V} (hgen : Generates S T)
    (t : V) (ht : t ∈ T) (hreplace : NonnegativeCombination (T.erase t) t) :
    Generates S (T.erase t) := by
  obtain ⟨d, hd, hdsum⟩ := hreplace
  intro x hx
  obtain ⟨c, hc, hcsum⟩ := hgen x hx
  refine ⟨fun v => c v + c t * d v, ?_, ?_⟩
  · intro v hv
    exact add_nonneg (hc v (Finset.mem_of_mem_erase hv))
      (mul_nonneg (hc t ht) (hd v hv))
  · calc
      (∑ v ∈ T.erase t, (c v + c t * d v) • v) =
          (∑ v ∈ T.erase t, c v • v) + c t • (∑ v ∈ T.erase t, d v • v) := by
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      _ = (∑ v ∈ T.erase t, c v • v) + c t • t := by rw [hdsum]
      _ = ∑ v ∈ T, c v • v := Finset.sum_erase_add T (fun v => c v • v) ht
      _ = x := hcsum

theorem exists_minimal_generators (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ Generates S T ∧
      ∀ U : Finset V, U ⊆ S → Generates S U → T.card ≤ U.card := by
  let candidates := S.powerset.filter (Generates S)
  have hnonempty : candidates.Nonempty := by
    refine ⟨S, Finset.mem_filter.mpr ⟨?_, generates_self S⟩⟩
    exact Finset.mem_powerset.mpr Finset.Subset.rfl
  obtain ⟨T, hT, hmin⟩ := candidates.exists_min_image Finset.card hnonempty
  obtain ⟨hTS, hgen⟩ := Finset.mem_filter.mp hT
  refine ⟨T, Finset.mem_powerset.mp hTS, hgen, ?_⟩
  intro U hUS hU
  exact hmin U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS, hU⟩)

end Feit.FinitePositiveConeGeneratorsR17
