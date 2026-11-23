import Feit.RootPositiveSpanSummandsR15
import Feit.CarterLongestConjugationR15

/-! Original subsystem longest choices are constructed by maximizing actual
Coxeter length inside the finite simple-reflection subgroup. Positive root
expansions extend reversal of its simple roots to the whole subsystem. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterStandardLongestConstructionR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterLongestConjugationR15 CarterRelativeWallSignR15
open RootBaseSpanSignsR15 RootCoxeterLengthR14 CarterGalleryRootCertificatesR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem positive_summands_mem (J : Finset I) (hJ : J ⊆ b.support)
    (i j k : I) (hi : b.IsPos i) (hj : b.IsPos j)
    (he : P.root k = P.root i + P.root j) (hk : k ∈ C.rootsIn J) :
    i ∈ C.rootsIn J ∧ j ∈ C.rootsIn J := by
  exact RootPositiveSpanSummandsR15.positive_summands_mem_span b J hJ i j k hi hj he hk

theorem reverses_of_simple (J : Finset I) (hJ : J ⊆ b.support) (w : D.W)
    (hsimple : ∀ a ∈ J, ¬ b.IsPos (C.act w a)) :
    ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act w a) := by
  intro a ha hp
  have h : b.IsPos a ∧ (a ∈ C.rootsIn J → ¬ b.IsPos (C.act w a)) := by
    apply hp.induction_on_add
    · intro i hi
      refine ⟨b.isPos_of_mem_support hi, ?_⟩
      intro hspan
      apply hsimple i
      by_contra hn
      exact simple_not_rootsIn C J hJ i hi hn hspan
    · intro i j k he hi hj
      have hjpos := b.isPos_of_mem_support hj
      refine ⟨hi.1.add hjpos he, ?_⟩
      intro hk
      obtain ⟨hiJ, hjJ⟩ := positive_summands_mem C J hJ i j k hi.1 hjpos he hk
      have hjmem : j ∈ J := by
        by_contra hn
        exact simple_not_rootsIn C J hJ j hj hn hjJ
      have hin : b.height (C.act w i) ≤ 0 := le_of_not_gt (hi.2 hiJ)
      have hjn : b.height (C.act w j) ≤ 0 := le_of_not_gt (hsimple j hjmem)
      have hmap : P.root (C.act w k) = P.root (C.act w i) + P.root (C.act w j) := by
        have ht := congrArg (RootPairing.Equiv.weightEquiv P P (C.rootWeyl w).val) he
        simpa only [map_add, CarterTransportedBaseR15.weight_root, RootCoordinates.act, MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, RootPairing.weylGroupToPerm,
          MonoidHom.domRestrict_apply, RootPairing.Equiv.indexHom_apply] using ht
      change ¬ 0 < b.height (C.act w k)
      rw [b.height_add hmap]
      omega
  exact h.2 ha

theorem exists_reverser (J : Finset I) :
    ∃ w : D.W, ∀ hJ : J ⊆ b.support,
      w ∈ subsystem C J ∧
      ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act w a) := by
  let s := (subsystem C J : Set D.W).toFinite.toFinset
  have hs : s.Nonempty := ⟨1, by simp [s]⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image s C.coxeter.length hs
  have hwmem : w ∈ subsystem C J := by simpa [s] using hw
  refine ⟨w, fun hJ => ⟨hwmem, reverses_of_simple C J hJ w ?_⟩⟩
  intro a ha hp
  have hreflection : rootReflection P C.rootWeyl a ∈ subsystem C J :=
    Subgroup.subset_closure ⟨a, ha, rfl⟩
  have hbound : C.coxeter.length (w * rootReflection P C.rootWeyl a) ≤
      C.coxeter.length w := by
    apply hmax _
    simpa [s] using (subsystem C J).mul_mem hwmem hreflection
  have hn : ¬ b.IsPos (rootAction P C.rootWeyl
      (w * rootReflection P C.rootWeyl a) a) := by
    rw [rootAction_reflection_self]
    exact fun h => ((reflected_self_pos_iff P b _).mp h) hp
  have hh := length_mul_reflection_lt_of_negative P b C.coxeter C.rootWeyl
    C.simple_compat (w * rootReflection P C.rootWeyl a) a
    (b.isPos_of_mem_support (hJ ha)) hn
  rw [mul_assoc, rootReflection_mul_self, mul_one] at hh
  exact (not_lt_of_ge hbound) hh

def choices : StandardLongestChoices C where
  value J := Classical.choose (exists_reverser C J)
  in_subgroup J hJ := (Classical.choose_spec (exists_reverser C J) hJ).1
  reverses J hJ := (Classical.choose_spec (exists_reverser C J) hJ).2

end Feit.CarterStandardLongestConstructionR15
