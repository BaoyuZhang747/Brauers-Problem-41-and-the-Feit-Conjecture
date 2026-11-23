import Feit.ActualScalarStaircaseClassificationR6
import Feit.SourceStaircaseRankBoundsR6

/-! Exhaust the actual graph-fixed staircase labels. The finite branch
choice and the unequal rank bound are conclusions, not supplied cases. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarStaircaseDichotomyR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _

theorem graph_dichotomy (lam : ScalarLabels L phi d n) (hn : 0<n)
    (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
    (z : Lˣ) (hgraph : ∀ x ∈ support (weight L phi d n lam),
      graphFixed (stabilizer (weight L phi d n lam)) z x) :
    (∃ c : Lˣ, ∃ a : ℕ, 0<a ∧
      pointLabel L phi d n lam=(fun x =>
        if x ∈ OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L phi d n lam))) c then staircase a else ⊥) ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c ∧
      n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2)) ∨
    (∃ c : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
      pointLabel L phi d n lam=FiniteSourceTwoColourTorusR6.scalarColour
        (Nat.card (stabilizer (weight L phi d n lam))) c a b ∧
      OrdinaryUniformRootCosetR6.Stable phi
        (Nat.card (stabilizer (weight L phi d n lam))) c ∧
      n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2+b*(b+1)/2)) := by
  obtain ⟨c,hc⟩ := support_nonempty L phi d n lam hn
  by_cases horbit : ∀ x ∈ support (weight L phi d n lam),
      c⁻¹*x ∈ stabilizer (weight L phi d n lam)
  · exact Or.inl ⟨c,ActualScalarStaircaseClassificationR6.uniform_classification
      L phi d n lam hn hstairs c hc horbit⟩
  · push_neg at horbit
    obtain ⟨e,he,hne⟩ := horbit
    exact Or.inr (ActualScalarStaircaseClassificationR6.unequal_classification
      L phi d n lam hn hstairs z c e hc he hne hgraph)

theorem unequal_rank_ge_four (lam : ScalarLabels L phi d n) (hn : 0<n)
    (a b : ℕ) (hb : 0<b) (hba : b<a)
    (hrank : n=Nat.card (stabilizer (weight L phi d n lam))*(a*(a+1)/2+b*(b+1)/2)) :
    4≤n := by
  have h := SourceStaircaseRankBoundsR6.unequal_rank_ge_four
    (stabilizer_order_pos L phi d n lam hn) hb hba
  rw [FiniteSourceTwoColourTorusR6.rank,StaircaseDimensionR3.staircase_card_eq,
    StaircaseDimensionR3.staircase_card_eq,← hrank] at h
  exact h

theorem uniform_rank_three {k a : ℕ} (hk : 0<k) (ha : 0<a)
    (hrank : k*(a*(a+1)/2)=3) : (k=3 ∧ a=1) ∨ (k=1 ∧ a=2) := by
  have hd : StaircaseInductionRestrictionR3.dimension a≤3 := by
    have h := Nat.le_mul_of_pos_left (StaircaseInductionRestrictionR3.dimension a) hk
    rw [StaircaseDimensionR3.dimension_eq] at h ⊢
    omega
  have ht := StaircaseDimensionR3.twice_dimension a
  have ha2 : a≤2 := by nlinarith
  have ha12 : a=1 ∨ a=2 := by omega
  rcases ha12 with h1 | h2
  · subst a
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.mul_one] at hrank
    exact Or.inl ⟨hrank,rfl⟩
  · subst a
    norm_num at hrank
    exact Or.inr ⟨by omega,rfl⟩

end Feit.ActualScalarStaircaseDichotomyR6
