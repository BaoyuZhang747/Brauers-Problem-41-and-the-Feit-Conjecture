import Feit.LeviSylowNormalizerMembershipR16
import Feit.CarterNegativeLeviR16
import Feit.CarterNormalizerLeviMembershipR16
import Feit.CarterRelativeWallSignR15

/-! Original simple lifts belong to the root-generated Levi. The proof uses
actual positive and negative radicals, a Sylow adjustment in that same Levi,
and the original unipotent normalizer. No local BN-pair is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleLiftLeviR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterPositiveLeviUR15 CarterNegativeLeviR16
open CarterLongestConjugationR15 CarterRelativeWallSignR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem normalizes_generated (w : D.W) (A : Set I)
    (hA : ∀ a, C.act w a ∈ A ↔ a ∈ A) :
    C.representative w ∈ Subgroup.normalizer (C.generatedRoots A : Set G) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change C.conjugate (C.representative w) (C.generatedRoots A) = _
  rw [generatedRoots_conjugate C hBN hroot]
  congr 1
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hA z).mpr hz
  · intro ha
    refine ⟨(C.act w).symm a, ?_, (C.act w).apply_symm_apply a⟩
    apply (hA _).mp
    simpa only [Equiv.apply_symm_apply] using ha

include hBN hroot in
theorem subsystem_normalizes_levi (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ subsystem C J) :
    C.representative w ∈ Subgroup.normalizer (C.levi J : Set G) := by
  have hn := normalizes_generated C hBN hroot w (C.rootsIn J)
    ((closure_preserves C J hJ w hw).1 J (fun _ h => h))
  have hT : C.representative w ∈ Subgroup.normalizer (D.T : Set G) :=
    normalizer_torus (D := D) (C.lift w).property
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change (D.T ⊔ C.generatedRoots (C.rootsIn J)).map _ = _
  rw [Subgroup.map_sup, Subgroup.mem_normalizer_iff_map_conj_eq.mp hT,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp hn]
  rfl

include hBN hroot in
theorem subsystem_normalizes_radical (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ subsystem C J) :
    C.representative w ∈ Subgroup.normalizer (C.radical b J : Set G) := by
  apply normalizes_generated C hBN hroot w {a | b.IsPos a ∧ a ∉ C.rootsIn J}
  intro a
  have hs := (closure_preserves C J hJ w hw).1 J (fun _ h => h) a
  constructor
  · rintro ⟨hp, hn⟩
    have ha : a ∉ C.rootsIn J := fun h => hn (hs.mpr h)
    exact ⟨((closure_preserves C J hJ w hw).2 a ha).mp hp, ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨((closure_preserves C J hJ w hw).2 a ha).mpr hp,
      fun h => ha (hs.mp h)⟩

include hBN hroot in
theorem subsystem_normalizes_negativeRadical (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ subsystem C J) :
    C.representative w ∈ Subgroup.normalizer (negativeRadical C J : Set G) := by
  apply normalizes_generated C hBN hroot w {a | ¬b.IsPos a ∧ a ∉ C.rootsIn J}
  intro a
  have hs := (closure_preserves C J hJ w hw).1 J (fun _ h => h) a
  constructor
  · rintro ⟨hp, hn⟩
    have ha : a ∉ C.rootsIn J := fun h => hn (hs.mpr h)
    exact ⟨fun h => hp (((closure_preserves C J hJ w hw).2 a ha).mpr h), ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨fun h => hp (((closure_preserves C J hJ w hw).2 a ha).mp h),
      fun h => ha (hs.mp h)⟩

variable {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)

include hBN hroot pin hproduct hgeo in
theorem simple_representative_mem_levi (J : Finset I) (hJ : J ⊆ b.support)
    (a : I) (ha : a ∈ J) :
    C.representative (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)) ∈ C.levi J := by
  letI : Fact p.Prime := ⟨hBN.prime⟩
  let w := C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)
  have hw : w ∈ subsystem C J := Subgroup.subset_closure ⟨a, ha, rfl⟩
  have hnL := subsystem_normalizes_levi C hBN hroot J hJ w hw
  have hnR := subsystem_normalizes_radical C hBN hroot J hJ w hw
  have hnS := subsystem_normalizes_negativeRadical C hBN hroot J hJ w hw
  have hs := hgeo.full J hJ
  have hLR : C.levi J ≤ Subgroup.normalizer (C.radical b J : Set G) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show C.radical b J ≤ C.levi J ⊔ C.radical b J from le_sup_right)).mp hs.normal)
  have hU : ((CarterLeviSylowR16.leviSylow C pin hproduct hBN hgeo J hJ :
      Sylow p (C.levi J)) : Subgroup (C.levi J)).map (C.levi J).subtype ⊔
      C.radical b J = D.U := by
    change ((positiveLeviU C J).subgroupOf (C.levi J)).map (C.levi J).subtype ⊔ _ = _
    rw [Subgroup.map_subgroupOf_eq_of_le (positiveLeviU_le_levi C J),
      positiveLeviU_sup_radical C hBN hproduct]
  have hB : D.B ≤ C.levi J ⊔ C.radical b J := by
    intro x hx
    obtain ⟨u, t, he⟩ := hBN.split_product ⟨x, hx⟩
    change x = (u : G) * (t : G) at he
    have hu : (u : G) ∈ C.levi J ⊔ C.radical b J := by
      have hle : D.U ≤ C.levi J ⊔ C.radical b J := by
        rw [← positiveLeviU_sup_radical C hBN hproduct J]
        exact sup_le_sup_right (positiveLeviU_le_levi C J) _
      exact hle u.property
    have ht : (t : G) ∈ C.levi J := (show D.T ≤ C.levi J from le_sup_left) t.property
    rw [he]
    exact (C.levi J ⊔ C.radical b J).mul_mem hu
      ((show C.levi J ≤ C.levi J ⊔ C.radical b J from le_sup_left) ht)
  have hn := LeviSylowNormalizerMembershipR16.mem_sup_of_normalizes
    (C.levi J) (C.radical b J) D.U D.B
    (CarterLeviSylowR16.leviSylow C pin hproduct hBN hgeo J hJ) hU hLR hB
    (CarterUnipotentNormalizerR16.normalizer_U_eq_B C pin hproduct hBN)
    (C.representative w) hnL hnR
  have hneg := negative_split C hBN hroot hgeo J hJ
  have hLS : C.levi J ≤ Subgroup.normalizer (negativeRadical C J : Set G) :=
    le_sup_left.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (show negativeRadical C J ≤ C.levi J ⊔ negativeRadical C J from le_sup_right)).mp
        hneg.normal)
  have hRU : C.radical b J ≤ D.U := by
    rw [← positiveLeviU_sup_radical C hBN hproduct J]
    exact le_sup_right
  exact LeviSylowNormalizerMembershipR16.mem_left_of_opposite_sylow
    (C.levi J) (C.radical b J) (negativeLeviU C J) (negativeRadical C J) D.U
    hs (hBN.U_pgroup.to_le hRU) (negativeSylow C hBN hproduct pin)
    (by rw [negativeSylow_coe]; exact negativeLeviU_sup_radical C hBN hproduct hroot J)
    (negativeLeviU_le_levi C J) hLS hRU
    (by rw [negativeSylow_coe]; exact CarterUnipotentNormalizerR16.U_inf_negativeU C pin hproduct)
    (C.representative w) hn hnL hnS

include hBN hroot pin hproduct hgeo in
theorem normalizer_mem_levi (J : Finset I) (hJ : J ⊆ b.support) (n : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n ∈ subsystem C J) :
    (n : G) ∈ C.levi J :=
  CarterNormalizerLeviMembershipR16.normalizer_mem_levi C J
    (simple_representative_mem_levi C hBN hroot pin hproduct hgeo J hJ) n hn

end Feit.CarterSimpleLiftLeviR16
