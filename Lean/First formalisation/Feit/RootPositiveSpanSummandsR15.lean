import Feit.RootBaseSpanSignsR15

/-! Positive summands in an actual simple-root span stay in that span.
Positive-root indecomposability recognizes the original simple roots. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.RootPositiveSpanSummandsR15
open RootBaseSpanSignsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} (b : P.Base)

theorem positive_summands_mem_span (J : Finset I) (hJ : J ⊆ b.support)
    (a c d : I) (ha : b.IsPos a) (hc : b.IsPos c)
    (hd : P.root d = P.root a + P.root c)
    (hspan : P.root d ∈ Submodule.span ℚ (P.root '' (J : Set I))) :
    P.root a ∈ Submodule.span ℚ (P.root '' (J : Set I)) ∧
      P.root c ∈ Submodule.span ℚ (P.root '' (J : Set I)) := by
  obtain ⟨f, hf, hfp, _⟩ := exists_signed_expansion b a
  obtain ⟨g, hg, hgp, _⟩ := exists_signed_expansion b c
  have hsum : (∑ j ∈ b.support, (f j + g j) • P.root j) = P.root d := by
    simp_rw [add_smul, Finset.sum_add_distrib, ← hf, ← hg, hd]
  have hz (i : I) (hi : i ∈ b.support) (hiJ : i ∉ J) : f i + g i = 0 := by
    apply coefficient_zero_off_span b J hJ (fun j => f j + g j) _ i hi hiJ
    rw [hsum]
    exact hspan
  have hfz (i : I) (hi : i ∈ b.support) (hiJ : i ∉ J) : f i = 0 := by
    have := hz i hi hiJ
    have := hfp ha i
    have := hgp hc i
    linarith
  have hgz (i : I) (hi : i ∈ b.support) (hiJ : i ∉ J) : g i = 0 := by
    have := hz i hi hiJ
    have := hfp ha i
    have := hgp hc i
    linarith
  constructor
  · rw [hf]
    exact sum_mem_span_of_zero_off b J f hfz
  · rw [hg]
    exact sum_mem_span_of_zero_off b J g hgz

theorem simple_indecomposable (a : I) (ha : a ∈ b.support)
    (i j : I) (hi : b.IsPos i) (hj : b.IsPos j)
    (heq : P.root a = P.root i + P.root j) : False := by
  have hh := b.height_add heq
  rw [RootPairing.Base.height_one_of_mem_support ha] at hh
  change 0 < b.height i at hi
  change 0 < b.height j at hj
  omega

variable [P.IsCrystallographic] [P.IsReduced]

theorem mem_support_of_indecomposable (a : I) (ha : b.IsPos a)
    (h : ∀ i j : I, b.IsPos i → b.IsPos j →
      P.root a = P.root i + P.root j → False) : a ∈ b.support := by
  have aux : b.IsPos a ∧ ((∀ i j : I, b.IsPos i → b.IsPos j →
      P.root a = P.root i + P.root j → False) → a ∈ b.support) := by
    apply ha.induction_on_add
    · intro i hi
      exact ⟨b.isPos_of_mem_support hi, fun _ => hi⟩
    · intro i j k heq hi hj
      refine ⟨hi.1.add (b.isPos_of_mem_support hj) heq, ?_⟩
      intro hk
      exact False.elim (hk i j hi.1 (b.isPos_of_mem_support hj) heq)
  exact aux.2 h

end Feit.RootPositiveSpanSummandsR15
