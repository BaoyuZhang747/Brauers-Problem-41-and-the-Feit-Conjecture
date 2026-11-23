import Feit.ConductorWidthAveraging
import Mathlib.GroupTheory.Index

/-! Cover a finite family of proper subgroups of one finite group. -/

namespace Feit.ConductorWidth

open scoped Classical

/-- A proper subgroup of a finite group contains at most half the elements. -/
@[to_additive proper_addSubgroup_half]
theorem proper_subgroup_half {D : Type*} [Group D] [Finite D]
    (H : Subgroup D) (hH : H ≠ ⊤) : 2 * Nat.card H ≤ Nat.card D := by
  have hi := H.one_lt_index_of_ne_top hH
  calc
    2 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hi
    _ = Nat.card D := H.index_mul_card

/-- A finite family of proper subgroups has a logarithmically bounded list
of elements meeting the complement of each subgroup. The identity lies in
every subgroup, giving the strictness in the averaging argument. -/
@[to_additive cover_proper_addSubgroups]
theorem cover_proper_subgroups {T D : Type*} [Group D] [Finite D]
    (s : Finset T) (H : T → Subgroup D) (proper : ∀ t ∈ s, H t ≠ ⊤) :
    ∃ ds : List D, ds.length ≤ Nat.log2 (s.card + 1) ∧
      ∀ t ∈ s, ∃ d ∈ ds, d ∉ H t := by
  classical
  letI := Fintype.ofFinite D
  apply cover_by_strict_halving s (fun d t => d ∉ H t)
  intro r hrs hr
  have hhalf (t : T) (ht : t ∈ r) :
      2 * (Finset.univ.filter (fun d : D => d ∈ H t)).card ≤ Fintype.card D := by
    have h := proper_subgroup_half (H t) (proper t (hrs ht))
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  obtain ⟨d, hd⟩ := strict_average r (fun d t => d ∈ H t) 1
    (fun t _ => (H t).one_mem) hhalf hr
  exact ⟨d, by simpa using hd⟩

/-- The same cover in the tuple convention used for conductor width. -/
@[to_additive cover_proper_addSubgroups_tuple]
theorem cover_proper_subgroups_tuple {T D : Type*} [Group D] [Finite D]
    (s : Finset T) (H : T → Subgroup D) (proper : ∀ t ∈ s, H t ≠ ⊤) :
    ∃ n : ℕ, ∃ d : Fin n → D, n ≤ Nat.log2 (s.card + 1) ∧
      ∀ t ∈ s, ∃ i : Fin n, d i ∉ H t := by
  obtain ⟨ds, hn, hds⟩ := cover_proper_subgroups s H proper
  refine ⟨ds.length, ds.get, hn, ?_⟩
  intro t ht
  obtain ⟨d, hd, hdt⟩ := hds t ht
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
  exact ⟨i, hi.symm ▸ hdt⟩

@[to_additive cover_proper_addSubgroups_below_power]
theorem cover_proper_subgroups_below_power {T D : Type*} [Group D] [Finite D]
    (s : Finset T) (H : T → Subgroup D) (proper : ∀ t ∈ s, H t ≠ ⊤)
    {k : ℕ} (hs : s.card < 2 ^ k - 1) :
    ∃ n : ℕ, ∃ d : Fin n → D, n < k ∧ ∀ t ∈ s, ∃ i : Fin n, d i ∉ H t := by
  obtain ⟨n, d, hn, hd⟩ := cover_proper_subgroups_tuple s H proper
  have hp : s.card + 1 < 2 ^ k := by omega
  have hl := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero s.card) hp
  rw [← Nat.log2_eq_log_two] at hl
  exact ⟨n, d, hn.trans_lt hl, hd⟩

end Feit.ConductorWidth
