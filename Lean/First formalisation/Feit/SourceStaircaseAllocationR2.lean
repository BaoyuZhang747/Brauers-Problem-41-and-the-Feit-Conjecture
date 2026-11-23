import Feit.StaircaseAllocationR2

/-! Source endpoint for selector_sample.tex, cla:staircase-allocation.
The k large copies and k small copies are enumerated separately by Fin k;
their union is precisely the source's 2k copies, independently of their order.
The skew diagrams, strip sizes and the removed first-row corner are literal
finite cell sets. The same-size condition in dominance is derived, not assumed.
No published mathematical input is required. -/

namespace Feit.StaircaseYoungDiagramsR2

open scoped BigOperators

/-- Translation from the zero-padded function to the source's one-based dᵢ. -/
theorem sourceParts_one_based {a b k i : ℕ} (hi : 1 ≤ i) (hia : i ≤ a - 1) :
    sourceParts a b k (i - 1) =
      if i ≤ b then k * (a + b + 2 - 2 * i) else k * (a + 1 - i) := by
  have hi' : i - 1 < a - 1 := by omega
  unfold sourceParts
  rw [if_pos hi']
  by_cases hb : i ≤ b
  · rw [if_pos hb, if_pos (show i - 1 < b by omega)]
    congr 1
    omega
  · rw [if_neg hb, if_neg (show ¬ i - 1 < b by omega)]
    congr 1
    omega

theorem sourceParts_zero_after {a b k i : ℕ} (hi : a - 1 ≤ i) :
    sourceParts a b k i = 0 := by
  exact if_neg (by omega)

theorem sourceParts_antitone {a b : ℕ} (hba : b < a) (k : ℕ) :
    Antitone (sourceParts a b k) := by
  rw [← transposeSum_residual_staircase hba k]
  exact transposeSum_antitone _ _

/-- Literal source implication. The stronger underlying result also proves
that containment suffices without the vertical-strip condition. -/
theorem staircase_allocation {a b k : ℕ} (hba : b < a) (_hb : 1 ≤ b) (_hk : 1 ≤ k)
    (σ τ : Fin k → YoungDiagram) (e f : Fin k → ℕ)
    (hσ : ∀ j, VerticalStrip (staircase a) (σ j))
    (hτ : ∀ j, VerticalStrip (staircase b) (τ j))
    (he : ∀ j, removed (staircase a) (σ j) = e j)
    (hf : ∀ j, removed (staircase b) (τ j) = f j)
    (hbudget : (∑ j, e j) + ∑ j, f j = k)
    (hdom : DominatesParts (transposeSum σ τ) (sourceParts a b k)) :
    (∀ j, e j = 1 ∧ (staircase a).cells \ (σ j).cells = {(0, a - 1)}) ∧
      (∀ j, f j = 0 ∧ τ j = staircase b) ∧
      transposeSum σ τ = sourceParts a b k := by
  have hbudget' : (∑ j, removed (staircase a) (σ j)) +
      ∑ j, removed (staircase b) (τ j) = k := by
    simpa only [he, hf] using hbudget
  have hall := allocation_of_containment hba σ τ (fun j => (hσ j).1)
    (fun j => (hτ j).1) hbudget' hdom
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine ⟨(he j).symm.trans (hall.1 j).1, ?_⟩
    rw [(hall.1 j).2]
    exact residual_sdiff a (by omega)
  · intro j
    exact ⟨(hf j).symm.trans (hall.2 j).1, (hall.2 j).2⟩
  · have hσ' : σ = fun _ => residual a := funext fun j => (hall.1 j).2
    have hτ' : τ = fun _ => staircase b := funext fun j => (hall.2 j).2
    rw [hσ', hτ']
    exact transposeSum_residual_staircase hba k

/-- Conversely the prescribed choices are genuine vertical strips, have exactly
the required total removal size, and give equality with the stated partition. -/
theorem staircase_allocation_converse {a b k : ℕ} (hba : b < a)
    (_hb : 1 ≤ b) (_hk : 1 ≤ k) :
    (∀ _j : Fin k, VerticalStrip (staircase a) (residual a) ∧
      removed (staircase a) (residual a) = 1 ∧
      (staircase a).cells \ (residual a).cells = {(0, a - 1)}) ∧
    (∀ _j : Fin k, VerticalStrip (staircase b) (staircase b) ∧
      removed (staircase b) (staircase b) = 0) ∧
    ((∑ _j : Fin k, removed (staircase a) (residual a)) +
      ∑ _j : Fin k, removed (staircase b) (staircase b) = k) ∧
    transposeSum (fun _ : Fin k => residual a) (fun _ : Fin k => staircase b) =
      sourceParts a b k := by
  have ha : 0 < a := by omega
  have hsmall : removed (staircase b) (staircase b) = 0 := by
    simp only [removed, Finset.sdiff_self, Finset.card_empty]
  refine ⟨fun _ => ⟨residual_vertical a, removed_residual a ha, residual_sdiff a ha⟩,
    ?_, ?_, transposeSum_residual_staircase hba k⟩
  · intro _
    exact ⟨⟨le_rfl, fun _ _ _ h hn _ _ => False.elim (hn h)⟩, hsmall⟩
  · simp only [removed_residual a ha, hsmall, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one, Nat.mul_zero, Nat.add_zero]

end Feit.StaircaseYoungDiagramsR2
