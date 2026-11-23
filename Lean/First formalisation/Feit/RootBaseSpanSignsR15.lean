import Feit.CarterRelativeWallSignR15

/-! Sign transfer modulo the span of an actual simple-root subfamily.
The coefficient signs come from the original root base. No sign transfer,
rank-one quotient recognition, or gallery property is supplied as data. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.RootBaseSpanSignsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} (b : P.Base)

theorem exists_signed_expansion (a : I) :
    ∃ f : I → ℚ, P.root a = ∑ i ∈ b.support, f i • P.root i ∧
      (b.IsPos a → ∀ i, 0 ≤ f i) ∧ (¬ b.IsPos a → ∀ i, f i ≤ 0) := by
  obtain ⟨f, _, hsign, heq⟩ := b.exists_root_eq_sum_int a
  refine ⟨fun i => (f i : ℚ), ?_, ?_, ?_⟩
  · simpa only [Int.cast_smul_eq_zsmul] using heq
  · intro hp i
    have hi : 0 ≤ f i := by
      rcases hsign with h | h
      · exact h.le i
      · have hh : b.height a ≤ 0 := by
          rw [RootPairing.Base.height_eq_sum (b := b) heq]
          exact Finset.sum_nonpos fun j _ => h.le j
        change 0 < b.height a at hp
        omega
    change 0 ≤ (f i : ℚ)
    exact_mod_cast hi
  · intro hn i
    have hi : f i ≤ 0 := by
      rcases hsign with h | h
      · have hh : 0 ≤ b.height a := by
          rw [RootPairing.Base.height_eq_sum (b := b) heq]
          exact Finset.sum_nonneg fun j _ => h.le j
        have hz := b.height_ne_zero a
        change ¬ 0 < b.height a at hn
        omega
      · exact h.le i
    change (f i : ℚ) ≤ 0
    exact_mod_cast hi

theorem coefficient_zero_off_span (J : Finset I) (hJ : J ⊆ b.support)
    (f : I → ℚ)
    (hf : (∑ i ∈ b.support, f i • P.root i) ∈
      Submodule.span ℚ (P.root '' (J : Set I)))
    (i : I) (hi : i ∈ b.support) (hiJ : i ∉ J) : f i = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : I → ℚ,
      ∑ j ∈ J, d j • P.root j = ∑ j ∈ b.support, f j • P.root j :=
    (Submodule.mem_span_image_finset_iff_exists_fun' ℚ).mp hf
  let d' : I → ℚ := fun j => if j ∈ J then d j else 0
  have hsum : ∑ j ∈ b.support, d' j • P.root j = ∑ j ∈ J, d j • P.root j := by
    calc
      _ = ∑ j ∈ J, d' j • P.root j :=
        (Finset.sum_subset hJ (fun j _ hj => by simp [d', hj])).symm
      _ = _ := Finset.sum_congr rfl (fun j hj => by simp [d', hj])
  have hc := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_root
    f d' (hsum.trans hd).symm i hi
  simpa only [d', if_neg hiJ] using hc

theorem sum_mem_span_of_zero_off (J : Finset I) (f : I → ℚ)
    (hf : ∀ i ∈ b.support, i ∉ J → f i = 0) :
    (∑ i ∈ b.support, f i • P.root i) ∈
      Submodule.span ℚ (P.root '' (J : Set I)) := by
  apply Submodule.sum_mem
  intro i hi
  by_cases hiJ : i ∈ J
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiJ, rfl⟩)
  · rw [hf i hi hiJ, zero_smul]
    exact Submodule.zero_mem _

theorem exists_nonzero_off_span (J : Finset I) (a : I) (f : I → ℚ)
    (hf : P.root a = ∑ i ∈ b.support, f i • P.root i)
    (ha : P.root a ∉ Submodule.span ℚ (P.root '' (J : Set I))) :
    ∃ i ∈ b.support, i ∉ J ∧ f i ≠ 0 := by
  by_contra! h
  apply ha
  rw [hf]
  exact sum_mem_span_of_zero_off b J f h

/-- Positive proportionality modulo an actual simple-root span forces the
same sign for roots outside that span. The sign follows from actual expansion
coefficients, rather than a quotient-positive-root premise. -/
theorem isPos_iff_of_positive_proportional (J : Finset I) (hJ : J ⊆ b.support)
    (a c : I) (s : ℚ) (hs : 0 < s)
    (ha : P.root a ∉ Submodule.span ℚ (P.root '' (J : Set I)))
    (hrel : P.root c - s • P.root a ∈
      Submodule.span ℚ (P.root '' (J : Set I))) : b.IsPos c ↔ b.IsPos a := by
  obtain ⟨f, hf, hfp, hfn⟩ := exists_signed_expansion b a
  obtain ⟨g, hg, hgp, hgn⟩ := exists_signed_expansion b c
  obtain ⟨i, hi, hiJ, hfi⟩ := exists_nonzero_off_span b J a f hf ha
  have hsum : (∑ j ∈ b.support, (g j - s * f j) • P.root j) =
      P.root c - s • P.root a := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← hg, ← hf]
  have hcoef : g i = s * f i := by
    apply sub_eq_zero.mp
    apply coefficient_zero_off_span b J hJ (fun j => g j - s * f j) _ i hi hiJ
    rw [hsum]
    exact hrel
  constructor
  · intro hp
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg hs (lt_of_le_of_ne (hfn hn i) hfi)
    rw [← hcoef] at hneg
    exact (not_lt_of_ge (hgp hp i)) hneg
  · intro hp
    by_contra hn
    have hpos := mul_pos hs (lt_of_le_of_ne (hfp hp i) hfi.symm)
    rw [← hcoef] at hpos
    exact (not_lt_of_ge (hgn hn i)) hpos

end Feit.RootBaseSpanSignsR15
