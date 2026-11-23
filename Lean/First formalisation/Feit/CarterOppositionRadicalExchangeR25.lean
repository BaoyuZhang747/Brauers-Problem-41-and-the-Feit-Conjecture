import Feit.CarterOppositionQuotientR24
import Feit.RootBaseSpanSignsR15
import Feit.CarterNegativeBaseR16
import Feit.CarterArbitraryMovingThetaR15
import Feit.CarterLeviSplitMapR15
import Feit.CarterFieldSubgroupStabilityR14

/-! Opposition exchanges the literal radicals outside the original Levi span.
The lift is the prescribed n, and the opposite Levi split is transported from
the positive one. No character fixing, field fixing of n, or order is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositionRadicalExchangeR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOppositionQuotientR24 CarterNegativeBaseR16
open CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (longest : StandardLongestChoices C) (J : Finset I) (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hJ hminus in
theorem opposition_rootsIn_iff (a : I) :
    C.act (opposition C longest J) a ∈ C.rootsIn J ↔ a ∈ C.rootsIn J := by
  simpa only [opposition_imageSimple C longest J hJ hminus] using
    CarterMovingRootSpanR14.rootsIn_act_iff C J (opposition C longest J) a

include hJ hminus in
theorem opposition_sign (a : I) (ha : a ∉ C.rootsIn J) :
    b.IsPos (C.act (opposition C longest J) a) ↔ ¬b.IsPos a := by
  have hn : P.root (negativeIndex P a) ∉ C.rootSpan J := by
    intro hm
    apply ha
    change P.root a ∈ C.rootSpan J
    rw [negativeIndex_root] at hm
    simpa only [neg_neg] using (C.rootSpan J).neg_mem hm
  have hr : P.root (C.act (opposition C longest J) a) -
      P.root (negativeIndex P a) ∈ C.rootSpan J := by
    apply (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mp
    change (C.rootSpan J).mkQ
      (P.root (C.act (opposition C longest J) a) - P.root (negativeIndex P a)) = 0
    rw [map_sub, negativeIndex_root, map_neg]
    change relativeRoot C J (C.act (opposition C longest J) a) -
      -relativeRoot C J a = 0
    rw [opposition_relativeRoot C longest J hJ hminus, sub_self]
  have hs := RootBaseSpanSignsR15.isPos_iff_of_positive_proportional b J hJ
    (negativeIndex P a) (C.act (opposition C longest J) a) 1 (by norm_num) hn
    (by simpa only [one_smul, RootCoordinates.rootSpan] using hr)
  apply hs.trans
  letI := P.indexNeg
  change b.IsPos (-a) ↔ ¬b.IsPos a
  exact RootPairing.Base.IsPos.neg_iff_not b a

include hJ hminus in
theorem opposition_positive_set :
    C.act (opposition C longest J) '' {a | b.IsPos a ∧ a ∉ C.rootsIn J} =
      {a | (negativeBase P b).IsPos a ∧ a ∉ C.rootsIn J} := by
  ext a
  constructor
  · rintro ⟨z, ⟨hz, hout⟩, rfl⟩
    refine ⟨(negativeBase_isPos P b _).mpr ?_, ?_⟩
    · intro hp
      exact ((opposition_sign C longest J hJ hminus z hout).mp hp) hz
    · intro hm
      exact hout ((opposition_rootsIn_iff C longest J hJ hminus z).mp hm)
  · rintro ⟨ha, hout⟩
    let z := (C.act (opposition C longest J)).symm a
    have he : C.act (opposition C longest J) z = a := Equiv.apply_symm_apply _ a
    have hz : z ∉ C.rootsIn J := by
      intro hm
      exact hout (he ▸ (opposition_rootsIn_iff C longest J hJ hminus z).mpr hm)
    refine ⟨z, ⟨?_, hz⟩, he⟩
    by_contra hp
    have hd := (opposition_sign C longest J hJ hminus z hz).mpr hp
    exact (negativeBase_isPos P b a).mp ha (he ▸ hd)

include hJ hminus in
theorem opposition_negative_set :
    C.act (opposition C longest J) ''
        {a | (negativeBase P b).IsPos a ∧ a ∉ C.rootsIn J} =
      {a | b.IsPos a ∧ a ∉ C.rootsIn J} := by
  ext a
  constructor
  · rintro ⟨z, ⟨hz, hout⟩, rfl⟩
    refine ⟨(opposition_sign C longest J hJ hminus z hout).mpr
      ((negativeBase_isPos P b z).mp hz), ?_⟩
    intro hm
    exact hout ((opposition_rootsIn_iff C longest J hJ hminus z).mp hm)
  · rintro ⟨ha, hout⟩
    let z := (C.act (opposition C longest J)).symm a
    have he : C.act (opposition C longest J) z = a := Equiv.apply_symm_apply _ a
    have hz : z ∉ C.rootsIn J := by
      intro hm
      exact hout (he ▸ (opposition_rootsIn_iff C longest J hJ hminus z).mpr hm)
    refine ⟨z, ⟨(negativeBase_isPos P b z).mpr ?_, hz⟩, he⟩
    exact (opposition_sign C longest J hJ hminus z hz).mp (he.symm ▸ ha)

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)
  (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = opposition C longest J)

include hJ hminus hBN hroot hn in
theorem positive_radical_conjugate :
    C.conjugate (n : G) (C.radical b J) = C.radical (negativeBase P b) J := by
  rw [CarterLiftAveragesR15.conjugate_lift C (C.radical b J)
    (CarterLiftAveragesR15.torus_le_normalizer_radical C hBN b J) n _ hn]
  change C.conjugate (C.representative (opposition C longest J))
    (C.generatedRoots {a | b.IsPos a ∧ a ∉ C.rootsIn J}) = _
  rw [CarterMovingRootGroupsR15.generatedRoots_conjugate C hBN hroot,
    opposition_positive_set C longest J hJ hminus]
  rfl

include hJ hminus hBN hroot hn in
theorem negative_radical_conjugate :
    C.conjugate (n : G) (C.radical (negativeBase P b) J) = C.radical b J := by
  rw [CarterLiftAveragesR15.conjugate_lift C (C.radical (negativeBase P b) J)
    (CarterLiftAveragesR15.torus_le_normalizer_radical C hBN (negativeBase P b) J) n _ hn]
  change C.conjugate (C.representative (opposition C longest J))
    (C.generatedRoots {a | (negativeBase P b).IsPos a ∧ a ∉ C.rootsIn J}) = _
  rw [CarterMovingRootGroupsR15.generatedRoots_conjugate C hBN hroot,
    opposition_negative_set C longest J hJ hminus]
  rfl

include hJ hminus hBN hroot hn in
theorem levi_conjugate : C.conjugate (n : G) (C.levi J) = C.levi J :=
  CarterArbitraryMovingThetaR15.levi_conjugate_lift C hBN hroot J J
    (opposition C longest J) (opposition_imageSimple C longest J hJ hminus) n hn

include hJ hminus hBN hroot hn in
theorem lift_normalizes_levi : (n : G) ∈ Subgroup.normalizer (C.levi J : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    (levi_conjugate C longest J hJ hminus hBN hroot n hn)

include hJ hminus hBN hroot hn in
theorem negative_split (h : LeviSplit (C.levi J) (C.radical b J)) :
    LeviSplit (C.levi J) (C.radical (negativeBase P b) J) := by
  have hm := CarterLeviSplitMapR15.map (MulAut.conj (n : G)).toMonoidHom
    (MulAut.conj (n : G)).injective h
  change LeviSplit (C.conjugate (n : G) (C.levi J))
    (C.conjugate (n : G) (C.radical b J)) at hm
  rwa [levi_conjugate C longest J hJ hminus hBN hroot n hn,
    positive_radical_conjugate C longest J hJ hminus hBN hroot n hn] at hm

include hJ hminus hBN hroot hn in
theorem parabolic_card_eq :
    Nat.card (C.parabolic b J) = Nat.card (C.parabolic (negativeBase P b) J) := by
  have hm : (C.parabolic b J).map (MulAut.conj (n : G)).toMonoidHom =
      C.parabolic (negativeBase P b) J := by
    change (C.levi J ⊔ C.radical b J).map (MulAut.conj (n : G)).toMonoidHom =
      C.levi J ⊔ C.radical (negativeBase P b) J
    rw [Subgroup.map_sup]
    change C.conjugate (n : G) (C.levi J) ⊔ C.conjugate (n : G) (C.radical b J) = _
    rw [levi_conjugate C longest J hJ hminus hBN hroot n hn,
      positive_radical_conjugate C longest J hJ hminus hBN hroot n hn]
  have hc := Nat.card_congr ((MulAut.conj (n : G)).subgroupMap (C.parabolic b J)).toEquiv
  change Nat.card (C.parabolic b J) =
    Nat.card ((C.parabolic b J).map (MulAut.conj (n : G)).toMonoidHom) at hc
  rwa [hm] at hc

variable {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

include hJ hminus hBN hroot hn in
theorem action_levi_map :
    (C.levi J).map (MulAut.conj (n : G) * F.phi).toMonoidHom = C.levi J := by
  change (C.levi J).map ((MulAut.conj (n : G)).toMonoidHom.comp F.phi.toMonoidHom) = _
  rw [← Subgroup.map_map, F.levi_map]
  exact levi_conjugate C longest J hJ hminus hBN hroot n hn

include hJ hminus hBN hroot hn in
theorem action_positive_radical_map :
    (C.radical b J).map (MulAut.conj (n : G) * F.phi).toMonoidHom =
      C.radical (negativeBase P b) J := by
  change (C.radical b J).map
    ((MulAut.conj (n : G)).toMonoidHom.comp F.phi.toMonoidHom) = _
  rw [← Subgroup.map_map, F.radical_map]
  exact positive_radical_conjugate C longest J hJ hminus hBN hroot n hn

include hJ hminus hBN hroot hn in
theorem action_negative_radical_map :
    (C.radical (negativeBase P b) J).map (MulAut.conj (n : G) * F.phi).toMonoidHom =
      C.radical b J := by
  change (C.radical (negativeBase P b) J).map
    ((MulAut.conj (n : G)).toMonoidHom.comp F.phi.toMonoidHom) = _
  rw [← Subgroup.map_map, F.radical_map]
  exact negative_radical_conjugate C longest J hJ hminus hBN hroot n hn

include hJ hminus hBN hroot hn in
theorem action_positive_parabolic_map :
    (C.parabolic b J).map (MulAut.conj (n : G) * F.phi).toMonoidHom =
      C.parabolic (negativeBase P b) J := by
  change (C.levi J ⊔ C.radical b J).map (MulAut.conj (n : G) * F.phi).toMonoidHom =
    C.levi J ⊔ C.radical (negativeBase P b) J
  rw [Subgroup.map_sup,
    action_levi_map C longest J hJ hminus hBN hroot n hn F,
    action_positive_radical_map C longest J hJ hminus hBN hroot n hn F]

include hJ hminus hBN hroot hn in
theorem action_negative_parabolic_map :
    (C.parabolic (negativeBase P b) J).map (MulAut.conj (n : G) * F.phi).toMonoidHom =
      C.parabolic b J := by
  change (C.levi J ⊔ C.radical (negativeBase P b) J).map
    (MulAut.conj (n : G) * F.phi).toMonoidHom = C.levi J ⊔ C.radical b J
  rw [Subgroup.map_sup,
    action_levi_map C longest J hJ hminus hBN hroot n hn F,
    action_negative_radical_map C longest J hJ hminus hBN hroot n hn F]

end Feit.CarterOppositionRadicalExchangeR25
