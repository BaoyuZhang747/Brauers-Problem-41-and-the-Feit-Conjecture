import Feit.FiniteAdamsProductSupportR6
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-! Sorting a finite exponent vector increases each initial sum.
This is a proved permutation inequality, independent of Schur triangularity. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSortedPrefixR6
open FiniteAdamsProductSupportR6

variable {n : ℕ}

theorem padded_eq_sum (u : Fin n →₀ ℕ) (r : ℕ) :
    padded u r = ∑ i : Fin n, if i.val=r then u i else 0 := by
  by_cases hr : r<n
  · rw [padded, dif_pos hr, Finset.sum_eq_single (⟨r,hr⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hv : j.val ≠ r := fun h => hj (Fin.ext h)
      simp [hv]
    · simp
  · rw [padded, dif_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hv : i.val ≠ r := by intro h; exact hr (h ▸ i.isLt)
    simp [hv]

theorem prefix_eq_sum_filter (u : Fin n →₀ ℕ) (k : ℕ) :
    prefixSum u k = ∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val<k), u i := by
  simp_rw [prefixSum, padded_eq_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem orderEmbedding_val_le {m : ℕ} (e : Fin m ↪o Fin n) (i : Fin m) :
    i.val ≤ (e i).val := by
  have hall : ∀ k, ∀ hk:k<m, k ≤ (e ⟨k,hk⟩).val := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k<m := by omega
      have hi := ih hk'
      have hs := e.strictMono (show (⟨k,hk'⟩ : Fin m) < ⟨k+1,hk⟩ from Nat.lt_succ_self k)
      change (e ⟨k,hk'⟩).val < (e ⟨k+1,hk⟩).val at hs
      omega
  exact hall i.val i.isLt

theorem sum_subset_le_initial (f : Fin n → ℕ) (hf : Antitone f) (s : Finset (Fin n)) :
    (∑ i∈s, f i) ≤ ∑ i : Fin s.card,
      f ⟨i.val, i.isLt.trans_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ s)⟩ := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.sum_map]
  apply Finset.sum_le_sum
  intro i _
  apply hf
  exact orderEmbedding_val_le (s.orderEmbOfFin rfl) i

theorem prefix_permutation_le (u : Fin n →₀ ℕ) (hu : Antitone (fun i => u i))
    (e : Equiv.Perm (Fin n)) (k : ℕ) :
    (∑ i ∈ (Finset.univ.filter fun i : Fin n => i.val<k), u (e i)) ≤ prefixSum u k := by
  let t : Finset (Fin n) := Finset.univ.filter fun i => i.val<k
  let s := t.map e.toEmbedding
  have hs : s.card=t.card := Finset.card_map _
  have hcard : t.card≤k := by
    let f : t → Fin k := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hv := congrArg (fun z : Fin k => z.val) hij
      exact Subtype.ext (Fin.ext hv)
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have ht (i : Fin t.card) : (t.orderEmbOfFin rfl i).val=i.val := by
    have he := Finset.orderEmbOfFin_unique (s:=t) rfl
      (f:=fun j : Fin t.card => (⟨j.val,j.isLt.trans_le
        (by simpa only [Fintype.card_fin] using Finset.card_le_univ t)⟩ : Fin n))
      (fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt.trans_le hcard⟩)
      (fun _ _ h => h)
    exact (congrArg (fun f => (f i).val) he).symm
  rw [prefix_eq_sum_filter]
  change _ ≤ ∑ i∈t, u i
  have heq : (∑ i∈t, u (e i)) = ∑ i∈s, u i := by
    simp only [s,Finset.sum_map,Equiv.toEmbedding_apply]
  rw [heq]
  have bound := sum_subset_le_initial (fun i => u i) hu s
  refine bound.trans_eq ?_
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ t rfl,Finset.sum_map]
  apply Fintype.sum_equiv (finCongr hs)
  intro i
  congr 1
  exact Fin.ext (ht (finCongr hs i)).symm

end Feit.FiniteSortedPrefixR6
