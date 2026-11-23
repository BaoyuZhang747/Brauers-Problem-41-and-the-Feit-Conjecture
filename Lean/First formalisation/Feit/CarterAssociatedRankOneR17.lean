import Feit.CarterSharedSimpleRankOneR17
import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterLiftGammaComparisonR15

/-! The actual admissible rank-one witness reaches the original standard
rank-one carrier when its simple set does. The entire bases need not agree.
The literal arbitrary-lift representation retains the same degree condition. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAssociatedRankOneR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterMovingRankOneR15 CarterArbitraryMovingThetaR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem wall_standard_conjugate (longest : SubsystemLongestChoices C)
    (base : P.Base) (J K : Finset I) (w : D.W) (hw : C.imageSimple w J = K)
    (a : I) (hbase : insert a J ⊆ base.support)
    (hstandard : insert (C.act w a) K ⊆ b.support) :
    wall C longest b K (C.act w a) = w * wall C longest base J a * w⁻¹ := by
  have hm := rankOne_subset C w base J K hw a hbase
  have he := CarterAllBaseLongestConjugationR15.wall_conjugate
    C longest base w J a hbase
  rw [hw] at he
  rw [CarterSharedSimpleLongestR17.wall_eq_of_shared_support
    C longest (movedBase C w base) K (C.act w a) hstandard hm] at he
  exact he

theorem unequalRankOneDegrees_standard_iff {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (base : P.Base) (J K : Finset I) (w : D.W) (hw : C.imageSimple w J = K)
    (a : I) (hbase : insert a J ⊆ base.support)
    (hstandard : insert (C.act w a) K ⊆ b.support)
    (n : D.N) (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    unequalRankOneDegrees C hgeo b K (C.act w a) hstandard
      (transportedRho C J K (n : G) (inverse_levi_mem C hBN hroot J K w hw n hn) rho) ↔
      unequalRankOneDegrees C hgeo base J a hbase rho := by
  let rho' := transportedRho C J K (n : G)
    (inverse_levi_mem C hBN hroot J K w hw n hn) rho
  let tau := movedRho C hBN hroot w J K hw rho
  have hchar : ∀ l : C.levi K, rho'.character l = tau.character l :=
    CarterLiftGammaComparisonR15.transported_character_eq_moved
      C hBN hroot J K w hw n hn rho
  have hc := CarterGammaCharacterR15.unequalRankOneDegrees_iff
    C hgeo K rho' tau hchar b (C.act w a) hstandard
  have hm := rankOne_subset C w base J K hw a hbase
  have hs := CarterSharedSimpleRankOneR17.unequalRankOneDegrees_iff_of_shared_support
    C hgeo (movedBase C w base) K (C.act w a) hstandard hm tau
  have ht := unequalRankOneDegrees_moving_iff C hBN hroot w hgeo
    base J K hw a hbase rho
  exact hc.trans (hs.symm.trans ht)

end Feit.CarterAssociatedRankOneR17
