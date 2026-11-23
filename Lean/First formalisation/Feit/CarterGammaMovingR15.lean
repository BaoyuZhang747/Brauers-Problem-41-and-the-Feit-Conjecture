import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterMovingWallConditionsR15
import Feit.CarterBaseTransportLawsR15

/-! Covariance of the actual character-labelled Gamma, including its
existential arbitrary-base witness. The inverse base witness gives the reverse
implication without assuming Gamma covariance or a multiplicative section. -/
noncomputable section
open scoped Classical
namespace Feit.CarterGammaMovingR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterMovingPairStabilizerR15 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem wall_conditions_moving_iff (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (base : P.Base) (w : D.W)
    (J : Finset I) (a : I) (hK : insert a J ⊆ base.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    (C.act w a ∉ C.imageSimple w J ∧
      (wall C longest (movedBase C w base) (C.imageSimple w J) (C.act w a)) ^ 2 = 1 ∧
      pairStabilizes C (C.imageSimple w J)
        (movedRho C hBN hroot w J (C.imageSimple w J) rfl rho)
        (wall C longest (movedBase C w base) (C.imageSimple w J) (C.act w a)) ∧
      unequalRankOneDegrees C hgeo (movedBase C w base) (C.imageSimple w J) (C.act w a)
        (rankOne_subset C w base J (C.imageSimple w J) rfl a hK)
        (movedRho C hBN hroot w J (C.imageSimple w J) rfl rho)) ↔
    (a ∉ J ∧ (wall C longest base J a) ^ 2 = 1 ∧
      pairStabilizes C J rho (wall C longest base J a) ∧
      unequalRankOneDegrees C hgeo base J a hK rho) := by
  rw [CarterMovingWallConditionsR15.act_mem_imageSimple_iff,
    CarterAllBaseLongestConjugationR15.wall_conjugate C longest base w J a hK,
    CarterMovingWallConditionsR15.conjugate_square_eq_one_iff,
    pairStabilizes_moving_iff C hBN hroot w (wall C longest base J a) J
      (C.imageSimple w J) rfl,
    unequalRankOneDegrees_moving_iff C hBN hroot w hgeo base J
      (C.imageSimple w J) rfl a hK rho]

theorem Gamma_moving_iff (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
    (w : D.W) (J : Finset I) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) (a : I) :
    C.act w a ∈ Gamma C hgeo longest (C.imageSimple w J)
      (movedRho C hBN hroot w J (C.imageSimple w J) rfl rho) ↔
        a ∈ Gamma C hgeo longest J rho := by
  constructor
  · rintro ⟨ha, base', hK', hs, hp, hd⟩
    let base := movedBase C w⁻¹ base'
    have hb : movedBase C w base = base' := by
      simpa only [inv_inv] using CarterBaseTransportLawsR15.movedBase_inv C w⁻¹ base'
    have hi : C.imageSimple w⁻¹ (insert (C.act w a) (C.imageSimple w J)) = insert a J := by
      rw [CarterMovingParabolicR15.imageSimple_insert,
        CarterLongestConjugationR15.imageSimple_inv]
      have hc : C.act w⁻¹ (C.act w a) = a := by simp [RootCoordinates.act]
      rw [hc]
    have hK : insert a J ⊆ base.support := by
      have hk := CarterMovingParabolicR15.imageSimple_subset C w⁻¹ base'
        (insert (C.act w a) (C.imageSimple w J)) hK'
      rwa [hi] at hk
    have ht := (wall_conditions_moving_iff C hBN hroot hgeo longest base w J a hK rho).mp
      (by simpa only [hb] using (And.intro ha (And.intro hs (And.intro hp hd))))
    exact ⟨ht.1, base, hK, ht.2⟩
  · rintro ⟨ha, base, hK, hs, hp, hd⟩
    have ht := (wall_conditions_moving_iff C hBN hroot hgeo longest base w J a hK rho).mpr
      ⟨ha, hs, hp, hd⟩
    exact ⟨ht.1, movedBase C w base,
      rankOne_subset C w base J (C.imageSimple w J) rfl a hK, ht.2⟩

end Feit.CarterGammaMovingR15
