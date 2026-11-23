import Feit.CarterOppositionFullRadicalR28

/-! Attach the original opposition length to the manuscript's literal n_U:
the number of positive roots outside the original Levi subsystem. The
retained inversion-list dictionary and opposition signs supply the equality;
no root count, new positive system, or group-cardinality input is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositionRootCountR28
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterOppositionRadicalExchangeR25

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hJ hminus in
private theorem inversion_iff_outside (a : I) :
    (b.IsPos a ∧ ¬b.IsPos (C.act (opposition C longest J) a)) ↔
      b.IsPos a ∧ a ∉ C.rootsIn J := by
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    intro hmem
    exact hn (CarterPositiveSubsystemTransportR15.isPos_act_of_mem_rootsIn
      C J J hJ hJ (opposition C longest J)
      (opposition_imageSimple C longest J hJ hminus) a ha hmem)
  · rintro ⟨ha, hout⟩
    refine ⟨ha, ?_⟩
    intro hpos
    exact ((opposition_sign C longest J hJ hminus a hout).mp hpos) ha

include hJ hminus in
theorem length_eq_rootCount :
    C.coxeter.length (opposition C longest J) =
      (Finset.univ.filter (fun a : I => b.IsPos a ∧ a ∉ C.rootsIn J)).card := by
  classical
  obtain ⟨l, hl, hw⟩ := C.coxeter.exists_isReduced (opposition C longest J)
  obtain ⟨hnodup, hmem, hlen⟩ :=
    CarterReducedWordInversionDictionaryR15.reducedWordInversionDictionary C l hl
  have hs : (reversedSuffixRoots C l).toFinset =
      Finset.univ.filter (fun a : I => b.IsPos a ∧ a ∉ C.rootsIn J) := by
    ext a
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmem a, ← hw]
    exact inversion_iff_outside C longest J hJ hminus a
  calc
    C.coxeter.length (opposition C longest J) = (reversedSuffixRoots C l).length := by
      simpa only [hw] using hlen.symm
    _ = (reversedSuffixRoots C l).toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ = _ := congrArg Finset.card hs

end Feit.CarterOppositionRootCountR28
