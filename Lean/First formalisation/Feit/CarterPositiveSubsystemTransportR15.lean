import Feit.RootPositiveSpanSummandsR15
import Feit.CarterMovingRootSpanR14

/-! Positivity on an actual simple-root subsystem is preserved when the SAME
Weyl action maps its simple roots into the original positive simple roots.
The sign assertion is derived by positive-root induction, not supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveSubsystemTransportR15
open CarterSplitRootCarrierR14

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} (b : P.Base)

theorem mem_simple_of_mem_span (J : Finset I) (hJ : J ⊆ b.support)
    (a : I) (ha : a ∈ b.support)
    (hspan : P.root a ∈ Submodule.span ℚ (P.root '' (J : Set I))) : a ∈ J := by
  by_contra hnot
  have hs : (J : Set I) ⊆ (b.support : Set I) \ {a} := by
    intro i hi
    refine ⟨hJ hi, ?_⟩
    intro hie
    have he : i = a := hie
    exact hnot (he ▸ hi)
  exact b.linearIndepOn_root.notMem_span ha
    ((Submodule.span_mono (Set.image_mono hs)) hspan)

variable {G : Type*} [Group G] [Fintype G]
  [P.IsCrystallographic] [P.IsReduced]
  {b} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem isPos_act_of_mem_rootsIn (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K)
    (a : I) (ha : b.IsPos a) (hspan : a ∈ C.rootsIn J) :
    b.IsPos (C.act w a) := by
  have hsimple (i : I) (hi : i ∈ b.support)
      (his : P.root i ∈ C.rootSpan J) : b.IsPos (C.act w i) := by
    have hiJ := mem_simple_of_mem_span b J hJ i hi his
    apply b.isPos_of_mem_support
    apply hK
    rw [← himage]
    exact Finset.mem_map.mpr ⟨i, hiJ, rfl⟩
  have aux : b.IsPos a ∧
      (P.root a ∈ C.rootSpan J → b.IsPos (C.act w a)) := by
    apply ha.induction_on_add
    · intro i hi
      exact ⟨b.isPos_of_mem_support hi, hsimple i hi⟩
    · intro i j k heq hi hj
      have hjpos : b.IsPos j := b.isPos_of_mem_support hj
      refine ⟨hi.1.add hjpos heq, ?_⟩
      intro hks
      have hs := RootPositiveSpanSummandsR15.positive_summands_mem_span
        b J hJ i j k hi.1 hjpos heq hks
      have he := congrArg (fun x : X => (C.rootWeyl w) • x) heq
      have hm : P.root (C.act w k) = P.root (C.act w i) + P.root (C.act w j) := by
        simpa only [RootCoordinates.act, smul_add, P.weylGroup_apply_root] using he
      exact (hi.2 hs.1).add (hsimple j hj hs.2) hm
  exact aux.2 hspan

theorem isPos_act_iff_of_mem_rootsIn (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K)
    (a : I) (hspan : a ∈ C.rootsIn J) :
    b.IsPos (C.act w a) ↔ b.IsPos a := by
  have hcancel (i : I) : C.act w⁻¹ (C.act w i) = i := by
    simp [RootCoordinates.act]
  have hinv : C.imageSimple w⁻¹ K = J := by
    rw [← himage]
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hj
      change C.act w⁻¹ j = i at hji
      change C.act w k = j at hkj
      have he : k = i := by
        rw [← hkj, hcancel] at hji
        exact hji
      exact he ▸ hk
    · intro hi
      exact Finset.mem_map.mpr ⟨C.act w i,
        Finset.mem_map.mpr ⟨i, hi, rfl⟩, hcancel i⟩
  constructor
  · intro hp
    have hs : C.act w a ∈ C.rootsIn K := by
      rw [← himage]
      exact (CarterMovingRootSpanR14.rootsIn_act_iff C J w a).mpr hspan
    have h := isPos_act_of_mem_rootsIn C K J hK hJ w⁻¹ hinv (C.act w a) hp hs
    simpa only [hcancel] using h
  · exact fun hp => isPos_act_of_mem_rootsIn C J K hJ hK w himage a hp hspan

end Feit.CarterPositiveSubsystemTransportR15
