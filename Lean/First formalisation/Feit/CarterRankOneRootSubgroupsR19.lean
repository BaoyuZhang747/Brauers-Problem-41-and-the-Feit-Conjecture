import Feit.CarterNegativeLeviR16
import Feit.CarterUnipotentNormalizerR16

/-! The actual rank-one root span contains precisely the two opposite roots.
Its positive subgroup is the original simple root subgroup. Consequently an
element of the actual rank-one Levi normalizing that root subgroup belongs
to the original Borel. No rank-one matrix map or torus preimage is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRankOneRootSubgroupsR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 RootCoxeterLengthR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem rootsIn_singleton_iff (i a : I) :
    a ∈ C.rootsIn {i} ↔ a = i ∨ a = P.reflectionPerm i i := by
  constructor
  · intro ha
    have hm : P.root a ∈ Submodule.span ℚ ({P.root i} : Set X) := by
      simpa only [RootCoordinates.rootsIn, RootCoordinates.rootSpan,
        Finset.coe_singleton, Set.image_singleton, Set.mem_setOf_eq] using ha
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hdep : ¬ LinearIndependent ℚ ![P.root a, P.root i] := by
      intro h
      have hz := h.eq_zero_of_pair' (show (1 : ℚ) • P.root a = c • P.root i by
        simpa only [one_smul] using hc.symm)
      exact one_ne_zero hz.1
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) a i hdep with he | he
    · exact Or.inl (P.root.injective he)
    · right
      apply P.root.injective
      simpa only [P.root_reflectionPerm, P.reflection_apply_self] using he
  · rintro (ha | ha)
    · rw [ha]
      exact Submodule.subset_span ⟨i, Finset.mem_singleton_self _, rfl⟩
    · rw [ha]
      change P.root (P.reflectionPerm i i) ∈ C.rootSpan {i}
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      exact (C.rootSpan {i}).neg_mem
        (Submodule.subset_span ⟨i, Finset.mem_singleton_self _, rfl⟩)

theorem positive_rank_one_iff (i : b.support) (a : I) :
    b.IsPos a ∧ a ∈ C.rootsIn {i.val} ↔ a = i.val := by
  constructor
  · rintro ⟨hp, hm⟩
    rcases (rootsIn_singleton_iff C i.val a).mp hm with he | he
    · exact he
    · subst a
      exact ((CarterGalleryRootCertificatesR14.reflected_self_pos_iff P b i.val).mp hp
        (b.isPos_of_mem_support i.property)).elim
  · rintro rfl
    exact ⟨b.isPos_of_mem_support i.property,
      (rootsIn_singleton_iff C i.val i.val).mpr (Or.inl rfl)⟩

theorem positiveLeviU_singleton (i : b.support) :
    positiveLeviU C {i.val} = C.rootGroup i.val := by
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    rw [(positive_rank_one_iff C i a).mp ha]
  · exact le_iSup_of_le i.val
      (le_iSup_of_le ((positive_rank_one_iff C i i.val).mpr rfl) le_rfl)

theorem generated_rank_one (i : I) :
    C.generatedRoots (C.rootsIn {i}) =
      C.rootGroup i ⊔ C.rootGroup (P.reflectionPerm i i) := by
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    rcases (rootsIn_singleton_iff C i a).mp ha with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · apply sup_le
    · exact le_iSup_of_le i
        (le_iSup_of_le ((rootsIn_singleton_iff C i i).mpr (Or.inl rfl)) le_rfl)
    · exact le_iSup_of_le (P.reflectionPerm i i)
        (le_iSup_of_le ((rootsIn_singleton_iff C i _).mpr (Or.inr rfl)) le_rfl)

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)

include hBN pin hproduct hgeo in
theorem mem_B_of_mem_levi_normalizes_root (i : b.support) (g : G)
    (hg : g ∈ C.levi {i.val})
    (hn : g ∈ Subgroup.normalizer (C.rootGroup i.val : Set G)) : g ∈ D.B := by
  have hJ : ({i.val} : Finset I) ⊆ b.support := by
    intro a ha
    simpa only [Finset.mem_singleton.mp ha] using i.property
  have hs := hgeo.full {i.val} hJ
  have hLR : C.levi {i.val} ≤ Subgroup.normalizer (C.radical b {i.val} : Set G) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show C.radical b {i.val} ≤ C.levi {i.val} ⊔ C.radical b {i.val}
        from le_sup_right)).mp hs.normal)
  have hn' : g ∈ Subgroup.normalizer (positiveLeviU C {i.val} : Set G) := by
    rwa [positiveLeviU_singleton C i]
  have hU : g ∈ Subgroup.normalizer (D.U : Set G) := by
    rw [← positiveLeviU_sup_radical C hBN hproduct {i.val}]
    exact (Subgroup.normalizer_inf_normalizer_le_normalizer_sup
      (positiveLeviU C {i.val}) (C.radical b {i.val})) ⟨hn', hLR hg⟩
  rwa [CarterUnipotentNormalizerR16.normalizer_U_eq_B C pin hproduct hBN] at hU

end Feit.CarterRankOneRootSubgroupsR19
