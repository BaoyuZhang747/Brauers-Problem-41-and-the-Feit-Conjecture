import Feit.CarterOriginalBaseFactProposalsR14
import Feit.RootCoxeterLengthR14

/-! An actual relative wall sends its distinguished simple root to a negative
root. This follows from the original subsystem-longest choices: reflections
from J preserve signs outside span(J), while the larger longest reverses the
positive roots in span(J union {a}). No wall involution or wall sign is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallSignR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem mem_rootsIn_of_mem (J : Finset I) {a : I} (ha : a ∈ J) :
    a ∈ C.rootsIn J :=
  Submodule.subset_span ⟨a, ha, rfl⟩

theorem reflection_rootsIn_iff (J : Finset I) (i : I) (hi : i ∈ J) (a : I) :
    P.reflectionPerm i a ∈ C.rootsIn J ↔ a ∈ C.rootsIn J := by
  have hroot : P.root i ∈ C.rootSpan J := mem_rootsIn_of_mem C J hi
  have hf (z : I) (hz : z ∈ C.rootsIn J) :
      P.reflectionPerm i z ∈ C.rootsIn J := by
    change P.root (P.reflectionPerm i z) ∈ C.rootSpan J
    rw [P.root_reflectionPerm, P.reflection_apply_root]
    exact (C.rootSpan J).sub_mem hz ((C.rootSpan J).smul_mem _ hroot)
  constructor
  · intro h
    simpa only [P.reflectionPerm_self] using hf (P.reflectionPerm i a) h
  · exact hf a

theorem reflection_positive_iff (J : Finset I) (hJ : J ⊆ b.support)
    (i : I) (hi : i ∈ J) (a : I) (ha : a ∉ C.rootsIn J) :
    b.IsPos (P.reflectionPerm i a) ↔ b.IsPos a := by
  have hai : a ≠ i := by
    intro h
    subst a
    exact ha (mem_rootsIn_of_mem C J hi)
  have houtside : P.reflectionPerm i a ∉ C.rootsIn J :=
    fun h => ha ((reflection_rootsIn_iff C J i hi a).mp h)
  have hri : P.reflectionPerm i a ≠ i := by
    intro h
    apply houtside
    rw [h]
    exact mem_rootsIn_of_mem C J hi
  constructor
  · intro hp
    simpa only [P.reflectionPerm_self] using hp.reflectionPerm (hJ hi) hri
  · intro hp
    exact hp.reflectionPerm (hJ hi) hai

/-- Every element of the actual J-generated reflection subgroup preserves all
larger root spans and preserves positivity outside the J-root span. -/
theorem closure_preserves (J : Finset I) (hJ : J ⊆ b.support) (w : D.W)
    (hw : w ∈ Subgroup.closure {v | ∃ i ∈ J,
      v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)}) :
    (∀ K : Finset I, J ⊆ K → ∀ a : I,
      C.act w a ∈ C.rootsIn K ↔ a ∈ C.rootsIn K) ∧
    (∀ a : I, a ∉ C.rootsIn J → (b.IsPos (C.act w a) ↔ b.IsPos a)) := by
  refine Subgroup.closure_induction (p := fun w _ =>
    (∀ K : Finset I, J ⊆ K → ∀ a : I,
      C.act w a ∈ C.rootsIn K ↔ a ∈ C.rootsIn K) ∧
    (∀ a : I, a ∉ C.rootsIn J → (b.IsPos (C.act w a) ↔ b.IsPos a)))
    ?_ ?_ ?_ ?_ hw
  · rintro v ⟨i, hi, rfl⟩
    have hact (a : I) :
        C.act (C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)) a =
          P.reflectionPerm i a := by
      change RootCoxeterLengthR14.rootAction P C.rootWeyl
        (RootCoxeterLengthR14.rootReflection P C.rootWeyl i) a = _
      rw [RootCoxeterLengthR14.rootAction_reflection]
    constructor
    · intro K hJK a
      rw [hact]
      exact reflection_rootsIn_iff C K i (hJK hi) a
    · intro a ha
      rw [hact]
      exact reflection_positive_iff C J hJ i hi a ha
  · constructor
    · intro K hJK a
      simp [RootCoordinates.act]
    · intro a ha
      simp [RootCoordinates.act]
  · intro u v _ _ hu hv
    have hm (a : I) : C.act (u * v) a = C.act u (C.act v a) := by
      simp [RootCoordinates.act]
    constructor
    · intro K hJK a
      rw [hm]
      exact (hu.1 K hJK _).trans (hv.1 K hJK a)
    · intro a ha
      have hva : C.act v a ∉ C.rootsIn J :=
        fun h => ha ((hv.1 J (fun _ h => h) a).mp h)
      rw [hm]
      exact (hu.2 _ hva).trans (hv.2 a ha)
  · intro u _ hu
    have hc (a : I) : C.act u (C.act u⁻¹ a) = a := by
      simp [RootCoordinates.act]
    constructor
    · intro K hJK a
      have h := hu.1 K hJK (C.act u⁻¹ a)
      rw [hc] at h
      exact h.symm
    · intro a ha
      have hout : C.act u⁻¹ a ∉ C.rootsIn J := by
        intro h
        have h' := (hu.1 J (fun _ h => h) (C.act u⁻¹ a)).mpr h
        rw [hc] at h'
        exact ha h'
      have h := hu.2 (C.act u⁻¹ a) hout
      rw [hc] at h
      exact h.symm

theorem simple_not_rootsIn (J : Finset I) (hJ : J ⊆ b.support)
    (a : I) (ha : a ∈ b.support) (haJ : a ∉ J) : a ∉ C.rootsIn J := by
  intro h
  apply b.linearIndepOn_root.notMem_span ha
  apply Submodule.span_mono (Set.image_mono ?_) h
  intro i hi
  refine ⟨hJ hi, ?_⟩
  intro hia
  have hia' : i = a := hia
  subst i
  exact haJ hi

theorem standardWall_negative (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J) :
    ¬ b.IsPos (C.act (standardWall C longest J a) a) := by
  have hK : insert a J ⊆ b.support := Finset.insert_subset ha hJ
  have hw := closure_preserves C J hJ (longest.value J) (longest.in_subgroup J hJ)
  have hout := simple_not_rootsIn C J hJ a ha haJ
  have hp : b.IsPos (C.act (longest.value J) a) :=
    (hw.2 a hout).mpr (b.isPos_of_mem_support ha)
  have hr : C.act (longest.value J) a ∈ C.rootsIn (insert a J) :=
    (hw.1 (insert a J) (Finset.subset_insert a J) a).mpr
      (mem_rootsIn_of_mem C (insert a J) (Finset.mem_insert_self a J))
  have hn := longest.reverses (insert a J) hK _ hr hp
  simpa only [standardWall, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply] using hn

end Feit.CarterRelativeWallSignR15
