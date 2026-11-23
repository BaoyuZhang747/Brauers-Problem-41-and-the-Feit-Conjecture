import Feit.ConductorWidthAveragingSubgroups

/-! Prime-independent strict averaging with a geometric-sum threshold. -/

namespace Feit.ConductorWidth

open scoped BigOperators Classical

/-- `1 + b + ... + b^s`, in the recursive form used by strict averaging. -/
def geometricThreshold (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => 1 + b * geometricThreshold b s

theorem geometricThreshold_eq_sum (b s : ℕ) :
    geometricThreshold b s = ∑ i ∈ Finset.range (s + 1), b ^ i := by
  induction s with
  | zero => simp [geometricThreshold]
  | succ s ih =>
      rw [geometricThreshold, Finset.sum_range_succ' (fun i => b ^ i) (s + 1), ih]
      simp only [pow_zero, pow_succ, Finset.mul_sum, Nat.mul_comm, Nat.add_comm]

theorem strict_average_factor {T C : Type*} [Fintype C] (b : ℕ) (hb : 1 < b)
    (s : Finset T) (bad : C → T → Prop) (identity : C)
    (hidentity : ∀ t ∈ s, bad identity t)
    (hportion : ∀ t ∈ s,
      b * (Finset.univ.filter (fun c : C => bad c t)).card ≤ Fintype.card C)
    (hs : s.Nonempty) : ∃ c : C, b * (s.filter (bad c)).card < s.card := by
  classical
  by_contra! hall
  have hic : (s.filter (bad identity)).card = s.card := by
    congr 1
    exact Finset.filter_eq_self.mpr hidentity
  have hlo : Fintype.card C * s.card < ∑ c : C, b * (s.filter (bad c)).card := by
    calc
      Fintype.card C * s.card = ∑ _c : C, s.card := by simp
      _ < _ := Finset.sum_lt_sum (fun c _ => hall c)
        ⟨identity, Finset.mem_univ _, by
          rw [hic]
          simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hb hs.card_pos⟩
  have hhi : (∑ c : C, b * (s.filter (bad c)).card) ≤ Fintype.card C * s.card := by
    calc
      _ = b * ∑ c : C, (s.filter (bad c)).card := (Finset.mul_sum _ _ _).symm
      _ = b * ∑ t ∈ s, (Finset.univ.filter (fun c : C => bad c t)).card := by
        rw [missing_sum]
      _ = ∑ t ∈ s, b * (Finset.univ.filter (fun c : C => bad c t)).card := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _t ∈ s, Fintype.card C := Finset.sum_le_sum hportion
      _ = Fintype.card C * s.card := by simp [Nat.mul_comm]
  exact hlo.not_ge hhi

/-- Strict division by `b` removes fewer than `1+b+...+b^n` tests in `n`
choices. No availability assumption is needed when the test set is empty. -/
theorem cover_by_strict_factor {T C : Type*} (b : ℕ)
    (s : Finset T) (covers : C → T → Prop)
    (step : ∀ r : Finset T, r ⊆ s → r.Nonempty →
      ∃ c : C, b * (r.filter (fun t => ¬ covers c t)).card < r.card)
    {n : ℕ} (hcard : s.card < geometricThreshold b n) :
    ∃ cs : List C, cs.length ≤ n ∧ ∀ t ∈ s, ∃ c ∈ cs, covers c t := by
  classical
  induction n generalizing s with
  | zero =>
      have he : s = ∅ := Finset.card_eq_zero.mp (by simpa [geometricThreshold] using hcard)
      subst s
      exact ⟨[], by simp, by simp⟩
  | succ n ih =>
      by_cases he : s = ∅
      · subst s
        exact ⟨[], by simp, by simp⟩
      obtain ⟨c, hc⟩ := step s (fun _ h => h) (Finset.nonempty_iff_ne_empty.mpr he)
      let r := s.filter (fun t => ¬ covers c t)
      have hrs : r ⊆ s := Finset.filter_subset _ _
      have hbound : s.card ≤ b * geometricThreshold b n := by
        rw [geometricThreshold] at hcard
        omega
      have hr : r.card < geometricThreshold b n :=
        Nat.lt_of_mul_lt_mul_left (hc.trans_le hbound)
      obtain ⟨cs, hlen, hcover⟩ := ih r
        (fun q hq hne => step q (hq.trans hrs) hne) hr
      refine ⟨c :: cs, by simpa using Nat.add_le_add_right hlen 1, ?_⟩
      intro t ht
      by_cases hct : covers c t
      · exact ⟨c, by simp, hct⟩
      obtain ⟨d, hd, hdt⟩ := hcover t (Finset.mem_filter.mpr ⟨ht, hct⟩)
      exact ⟨d, List.mem_cons_of_mem c hd, hdt⟩

@[to_additive cover_addSubgroups_of_index_ge]
theorem cover_subgroups_of_index_ge {T D : Type*} [Group D] [Finite D]
    (b : ℕ) (hb : 1 < b) (s : Finset T) (H : T → Subgroup D)
    (hindex : ∀ t ∈ s, b ≤ (H t).index)
    {n : ℕ} (hcard : s.card < geometricThreshold b n) :
    ∃ ds : List D, ds.length ≤ n ∧ ∀ t ∈ s, ∃ d ∈ ds, d ∉ H t := by
  classical
  letI := Fintype.ofFinite D
  apply cover_by_strict_factor b s (fun d t => d ∉ H t) ?_ hcard
  intro r hrs hr
  have hportion (t : T) (ht : t ∈ r) :
      b * (Finset.univ.filter (fun d : D => d ∈ H t)).card ≤ Fintype.card D := by
    have h : b * Nat.card (H t) ≤ Nat.card D := by
      calc
        _ ≤ (H t).index * Nat.card (H t) := Nat.mul_le_mul_right _ (hindex t (hrs ht))
        _ = _ := (H t).index_mul_card
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  obtain ⟨d, hd⟩ := strict_average_factor b hb r (fun d t => d ∈ H t) 1
    (fun t _ => (H t).one_mem) hportion hr
  exact ⟨d, by simpa using hd⟩

/-- Pad the shorter list with identities, so all primary components can use
the same tuple length when their choices are combined. -/
@[to_additive cover_addSubgroups_of_index_ge_tuple]
theorem cover_subgroups_of_index_ge_tuple {T D : Type*} [Group D] [Finite D]
    (b : ℕ) (hb : 1 < b) (s : Finset T) (H : T → Subgroup D)
    (hindex : ∀ t ∈ s, b ≤ (H t).index)
    {n : ℕ} (hcard : s.card < geometricThreshold b n) :
    ∃ d : Fin n → D, ∀ t ∈ s, ∃ i : Fin n, d i ∉ H t := by
  classical
  obtain ⟨ds, hn, hds⟩ := cover_subgroups_of_index_ge b hb s H hindex hcard
  refine ⟨fun i => if h : i.val < ds.length then ds.get ⟨i.val, h⟩ else 1, ?_⟩
  intro t ht
  obtain ⟨d, hd, hdt⟩ := hds t ht
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
  refine ⟨⟨i.val, i.isLt.trans_le hn⟩, ?_⟩
  change (if h : i.val < ds.length then ds.get ⟨i.val, h⟩ else 1) ∉ H t
  rw [dif_pos i.isLt]
  exact hi.symm ▸ hdt

end Feit.ConductorWidth
