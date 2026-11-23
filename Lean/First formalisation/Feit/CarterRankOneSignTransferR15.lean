import Feit.RootBaseSpanSignsR15

/-! The rank-one sign transfer for the actual original root coordinates.
A positive root in span(K union {alpha}) outside span(K) has a positive
alpha coefficient. The original Weyl representation transports this relation,
and the sign-coherent simple-root expansion determines the transported sign. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterRankOneSignTransferR15
open CarterSplitRootCarrierR14 RootBaseSpanSignsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem positive_proportional_in_insert (J : Finset I) (hJ : J ⊆ b.support)
    (a : I) (ha : a ∈ b.support) (beta : I) (hpos : b.IsPos beta)
    (hin : beta ∈ C.rootsIn (insert a J)) (hout : beta ∉ C.rootsIn J) :
    ∃ s : ℚ, 0 < s ∧ P.root beta - s • P.root a ∈ C.rootSpan J := by
  obtain ⟨f, hf, hfp, _⟩ := exists_signed_expansion b beta
  have hrest : (∑ i ∈ b.support.erase a, f i • P.root i) ∈ C.rootSpan J := by
    apply Submodule.sum_mem
    intro i hi
    by_cases hiJ : i ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiJ, rfl⟩)
    · have hm : (∑ j ∈ b.support, f j • P.root j) ∈ C.rootSpan (insert a J) := by
        rw [← hf]
        exact hin
      have hnot : i ∉ insert a J := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(Finset.mem_erase.mp hi).1, hiJ⟩
      have hz := coefficient_zero_off_span b (insert a J) (Finset.insert_subset ha hJ)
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
  exact ⟨f a, lt_of_le_of_ne (hfp hpos a) hne.symm, hrel⟩

theorem weight_root (w : D.W) (a : I) :
    P.weylGroupRootRep (C.rootWeyl w) (P.root a) = P.root (C.act w a) :=
  P.weylGroup_apply_root (C.rootWeyl w) a

theorem weight_span_of_maps (w : D.W) (J K : Finset I)
    (hmap : ∀ a ∈ J, C.act w a ∈ K) (x : X) (hx : x ∈ C.rootSpan J) :
    P.weylGroupRootRep (C.rootWeyl w) x ∈ C.rootSpan K := by
  apply (Submodule.mapsTo_span (f := P.weylGroupRootRep (C.rootWeyl w)) ?_) hx
  rintro _ ⟨a, ha, rfl⟩
  rw [weight_root]
  exact ⟨C.act w a, hmap a ha, rfl⟩

/-- The sign of every positive root in the actual rank-one extension is
controlled by the distinguished simple root after the SAME inverse transport. -/
theorem inverse_transport_sign (J K : Finset I) (hJ : J ⊆ b.support)
    (hK : K ⊆ b.support) (w : D.W) (himage : C.imageSimple w J = K)
    (a : I) (ha : a ∈ b.support) (haK : a ∉ K)
    (beta : I) (hpos : b.IsPos beta) (hin : beta ∈ C.rootsIn (insert a K))
    (hout : beta ∉ C.rootsIn K) :
    b.IsPos (C.act w⁻¹ beta) ↔ b.IsPos (C.act w⁻¹ a) := by
  have hforward : ∀ i ∈ J, C.act w i ∈ K := by
    intro i hi
    rw [← himage]
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have hback : ∀ i ∈ K, C.act w⁻¹ i ∈ J := by
    intro i hi
    have hi' : i ∈ C.imageSimple w J := himage.symm ▸ hi
    change i ∈ J.map (C.act w).toEmbedding at hi'
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi'
    have he : C.act w⁻¹ i = j := by
      have h := congrArg (C.act w⁻¹) hji
      simpa [RootCoordinates.act] using h.symm
    simpa only [he] using hj
  have haout : P.root (C.act w⁻¹ a) ∉ C.rootSpan J := by
    intro h
    have hh := weight_span_of_maps C w J K hforward _ h
    rw [weight_root] at hh
    have hc : C.act w (C.act w⁻¹ a) = a := by simp [RootCoordinates.act]
    rw [hc] at hh
    exact CarterRelativeWallSignR15.simple_not_rootsIn C K hK a ha haK hh
  obtain ⟨s, hs, hrel⟩ := positive_proportional_in_insert C K hK a ha beta hpos hin hout
  have hm := weight_span_of_maps C w⁻¹ K J hback _ hrel
  have hrel' : P.root (C.act w⁻¹ beta) - s • P.root (C.act w⁻¹ a) ∈
      C.rootSpan J := by
    simpa only [map_sub, map_smul, weight_root] using hm
  exact isPos_iff_of_positive_proportional b J hJ (C.act w⁻¹ a)
    (C.act w⁻¹ beta) s hs haout hrel'

end Feit.CarterRankOneSignTransferR15
