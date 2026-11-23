import Feit.CarterPositiveLeviUR15
import Feit.CarterPositiveSubsystemTransportR15

/-! Original parabolics associated by the actual simple-root action have equal
cardinality. This uses positive-Levi conjugation and the derived radical
product count, with no assumed parabolic cardinality or induced dimension. -/
noncomputable section
namespace Feit.CarterParabolicCardinalityR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterMovingRootGroupsR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem card_conjugate (g : G) (H : Subgroup G) :
    Nat.card (C.conjugate g H) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv).symm

theorem positive_subsystem_image (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    C.act w '' {a | b.IsPos a ∧ a ∈ C.rootsIn J} =
      {a | b.IsPos a ∧ a ∈ C.rootsIn K} := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
      C J K hJ hK w himage z hz.1 hz.2, ?_⟩
    rw [← himage]
    exact (CarterMovingRootSpanR14.rootsIn_act_iff C J w z).mpr hz.2
  · intro ha
    obtain ⟨z, rfl⟩ := (C.act w).surjective a
    have hs : z ∈ C.rootsIn J := by
      apply (CarterMovingRootSpanR14.rootsIn_act_iff C J w z).mp
      rw [himage]
      exact ha.2
    exact ⟨z, ⟨(CarterPositiveSubsystemTransportR15.isPos_act_iff_of_mem_rootsIn
      C J K hJ hK w himage z hs).mp ha.1, hs⟩, rfl⟩

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem positiveLeviU_conjugate (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    C.conjugate (C.representative w) (positiveLeviU C J) = positiveLeviU C K := by
  unfold positiveLeviU
  rw [generatedRoots_conjugate C hBN hroot, positive_subsystem_image C J K hJ hK w himage]

include hBN hroot in
theorem positiveLeviU_card_eq (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    Nat.card (positiveLeviU C J) = Nat.card (positiveLeviU C K) := by
  rw [← positiveLeviU_conjugate C hBN hroot J K hJ hK w himage, card_conjugate]

include hBN hroot in
theorem radical_card_eq (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    Nat.card (C.radical b J) = Nat.card (C.radical b K) := by
  have hj := positiveLeviU_card_mul_radical C hBN hproduct hgeo J hJ
  have hk := positiveLeviU_card_mul_radical C hBN hproduct hgeo K hK
  rw [← positiveLeviU_card_eq C hBN hroot J K hJ hK w himage] at hk
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hj.trans hk.symm)

include hBN hroot in
theorem parabolic_card_eq (hproduct : ReducedWordProduct C) (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w : D.W) (himage : C.imageSimple w J = K) :
    Nat.card (C.parabolic b J) = Nat.card (C.parabolic b K) := by
  have hl : Nat.card (C.levi J) = Nat.card (C.levi K) := by
    have he := levi_conjugate C hBN hroot w J
    rw [himage] at he
    rw [← he, card_conjugate]
  have hj := split_card (C.levi J) (C.radical b J) (hgeo.full J hJ)
  have hk := split_card (C.levi K) (C.radical b K) (hgeo.full K hK)
  change Nat.card ↥(C.levi J ⊔ C.radical b J) = Nat.card ↥(C.levi K ⊔ C.radical b K)
  rw [← hj, ← hk, hl, radical_card_eq C hBN hroot hproduct hgeo J K hJ hK w himage]

end Feit.CarterParabolicCardinalityR15
