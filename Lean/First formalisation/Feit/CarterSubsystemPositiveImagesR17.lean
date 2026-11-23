import Feit.CarterPositiveSubsystemTransportR15
import Feit.CarterDistinguishedDoubleCosetR17

/-! A Weyl action positive on the specified simple roots is positive on all
positive roots in their actual span. Distinguished double-coset representatives
therefore preserve both corresponding positive subsystem root sets. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSubsystemPositiveImagesR17
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem positive_of_simple_images (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hsimple : ∀ a ∈ J, b.IsPos (C.act w a))
    (a : I) (ha : b.IsPos a) (hspan : a ∈ C.rootsIn J) :
    b.IsPos (C.act w a) := by
  have hbase (i : I) (hi : i ∈ b.support)
      (his : P.root i ∈ C.rootSpan J) : b.IsPos (C.act w i) :=
    hsimple i (CarterPositiveSubsystemTransportR15.mem_simple_of_mem_span b J hJ i hi his)
  have aux : b.IsPos a ∧ (P.root a ∈ C.rootSpan J → b.IsPos (C.act w a)) := by
    apply ha.induction_on_add
    · intro i hi
      exact ⟨b.isPos_of_mem_support hi, hbase i hi⟩
    · intro i j k heq hi hj
      have hjpos : b.IsPos j := b.isPos_of_mem_support hj
      refine ⟨hi.1.add hjpos heq, ?_⟩
      intro hks
      have hs := RootPositiveSpanSummandsR15.positive_summands_mem_span
        b J hJ i j k hi.1 hjpos heq hks
      have he := congrArg (fun x : X => (C.rootWeyl w) • x) heq
      have hm : P.root (C.act w k) = P.root (C.act w i) + P.root (C.act w j) := by
        simpa only [RootCoordinates.act, smul_add, P.weylGroup_apply_root] using he
      exact (hi.2 hs.1).add (hbase j hj hs.2) hm
  exact aux.2 hspan

theorem exists_positive_subsystems (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W) :
    ∃ x : D.W, CarterDistinguishedDoubleCosetR17.inDoubleCoset C J K w x ∧
      (∀ a ∈ C.rootsIn K, b.IsPos a → b.IsPos (C.act x a)) ∧
      (∀ a ∈ C.rootsIn J, b.IsPos a → b.IsPos (C.act x⁻¹ a)) := by
  obtain ⟨x, hx, _, hp, hi⟩ :=
    CarterDistinguishedDoubleCosetR17.exists_minimal_positive C J K hJ hK w
  exact ⟨x, hx, fun a ha hpos => positive_of_simple_images C K hK x hp a hpos ha,
    fun a ha hpos => positive_of_simple_images C J hJ x⁻¹ hi a hpos ha⟩

end Feit.CarterSubsystemPositiveImagesR17
