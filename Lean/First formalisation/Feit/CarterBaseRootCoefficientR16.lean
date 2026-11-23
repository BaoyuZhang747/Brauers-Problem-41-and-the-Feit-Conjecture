import Feit.CarterRankOneSignTransferR15

/-! At any actual base, a root in a one-simple-root extension has a nonzero
coefficient modulo the original Levi span. Its sign is the actual base sign;
no normalized relative root system or root-reflection formula is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterBaseRootCoefficientR16
open CarterSplitRootCarrierR14 RootBaseSpanSignsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem coefficient_in_insert (base : P.Base) (J : Finset I)
    (hJ : J ⊆ base.support) (a : I) (ha : a ∈ base.support)
    (beta : I) (hin : beta ∈ C.rootsIn (insert a J))
    (hout : beta ∉ C.rootsIn J) :
    ∃ s : ℚ, s ≠ 0 ∧ P.root beta - s • P.root a ∈ C.rootSpan J ∧
      (base.IsPos beta ↔ 0 < s) := by
  obtain ⟨f, hf, hfp, hfn⟩ := exists_signed_expansion base beta
  have hrest : (∑ i ∈ base.support.erase a, f i • P.root i) ∈ C.rootSpan J := by
    apply Submodule.sum_mem
    intro i hi
    by_cases hiJ : i ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiJ, rfl⟩)
    · have hm : (∑ j ∈ base.support, f j • P.root j) ∈ C.rootSpan (insert a J) := by
        rw [← hf]
        exact hin
      have hnot : i ∉ insert a J := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(Finset.mem_erase.mp hi).1, hiJ⟩
      have hz := coefficient_zero_off_span base (insert a J) (Finset.insert_subset ha hJ)
        f hm i (Finset.mem_erase.mp hi).2 hnot
      rw [hz, zero_smul]
      exact Submodule.zero_mem _
  have hrel : P.root beta - f a • P.root a ∈ C.rootSpan J := by
    rw [hf, ← Finset.sum_erase_add _ _ ha, add_sub_cancel_right]
    exact hrest
  have hne : f a ≠ 0 := by
    intro hz
    apply hout
    change P.root beta ∈ C.rootSpan J
    simpa only [hz, zero_smul, sub_zero] using hrel
  refine ⟨f a, hne, hrel, ?_⟩
  constructor
  · intro hp
    exact lt_of_le_of_ne (hfp hp a) hne.symm
  · intro hs
    by_contra hn
    exact (not_lt_of_ge (hfn hn a)) hs

theorem relative_coefficient (base : P.Base) (J : Finset I)
    (hJ : J ⊆ base.support) (a : I) (ha : a ∈ base.support)
    (beta : I) (hin : beta ∈ C.rootsIn (insert a J))
    (hout : beta ∉ C.rootsIn J) :
    ∃ s : ℚ, s ≠ 0 ∧ relativeRoot C J beta = s • relativeRoot C J a ∧
      (base.IsPos beta ↔ 0 < s) := by
  obtain ⟨s, hs, hrel, hpos⟩ := coefficient_in_insert C base J hJ a ha beta hin hout
  refine ⟨s, hs, ?_, hpos⟩
  apply sub_eq_zero.mp
  have hzero : (C.rootSpan J).mkQ (P.root beta - s • P.root a) = 0 :=
    (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hrel
  simpa only [map_sub, map_smul, relativeRoot] using hzero

end Feit.CarterBaseRootCoefficientR16
