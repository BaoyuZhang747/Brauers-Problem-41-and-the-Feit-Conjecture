import Feit.CarterMovingPairStabilizerR15
import Feit.CarterLongestConjugationR15

/-! Transport the actual wall conditions witnessed by the original base.
This does not replace the existential base in Gamma by the original base. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingWallConditionsR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRankOneR15 CarterMovingPairStabilizerR15 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem act_mem_imageSimple_iff (w : D.W) (J : Finset I) (a : I) :
    C.act w a ∈ C.imageSimple w J ↔ a ∈ J := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp h
    exact (C.act w).injective he ▸ hz
  · intro h
    exact Finset.mem_map.mpr ⟨a, h, rfl⟩

theorem wall_moving (longest : SubsystemLongestChoices C) (w : D.W)
    (J : Finset I) (a : I) (hK : insert a J ⊆ b.support) :
    wall C longest (movedBase C w b) (C.imageSimple w J) (C.act w a) =
      w * wall C longest b J a * w⁻¹ := by
  let first : StandardLongestChoices C :=
    { value := longest.value b
      in_subgroup := longest.in_subgroup b
      reverses := longest.reverses b }
  exact CarterLongestConjugationR15.wall_conjugate C first longest w J
    (fun _ hx => hK (Finset.mem_insert_of_mem hx)) a
    (hK (Finset.mem_insert_self a J))

theorem conjugate_square_eq_one_iff (w v : D.W) :
    (w * v * w⁻¹) ^ 2 = 1 ↔ v ^ 2 = 1 := by
  have h : (MulAut.conj w) (v ^ 2) = (MulAut.conj w) 1 ↔ v ^ 2 = 1 :=
    (MulAut.conj w).injective.eq_iff
  simpa only [map_pow, map_one, MulAut.conj_apply] using h

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

theorem wall_conditions_moving_iff (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (w : D.W) (J : Finset I) (a : I)
    (hK : insert a J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    (C.act w a ∉ C.imageSimple w J ∧
      (wall C longest (movedBase C w b) (C.imageSimple w J) (C.act w a)) ^ 2 = 1 ∧
      pairStabilizes C (C.imageSimple w J)
        (movedRho C hBN hroot w J (C.imageSimple w J) rfl ρ)
        (wall C longest (movedBase C w b) (C.imageSimple w J) (C.act w a)) ∧
      unequalRankOneDegrees C hgeo (movedBase C w b) (C.imageSimple w J) (C.act w a)
        (rankOne_subset C w b J (C.imageSimple w J) rfl a hK)
        (movedRho C hBN hroot w J (C.imageSimple w J) rfl ρ)) ↔
    (a ∉ J ∧ (wall C longest b J a) ^ 2 = 1 ∧
      pairStabilizes C J ρ (wall C longest b J a) ∧
      unequalRankOneDegrees C hgeo b J a hK ρ) := by
  rw [act_mem_imageSimple_iff, wall_moving C longest w J a hK,
    conjugate_square_eq_one_iff,
    pairStabilizes_moving_iff C hBN hroot w (wall C longest b J a) J
      (C.imageSimple w J) rfl,
    unequalRankOneDegrees_moving_iff C hBN hroot w hgeo b J
      (C.imageSimple w J) rfl a hK ρ]

theorem gamma_moving_of_original_base (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (w : D.W) (J : Finset I) (a : I)
    (hK : insert a J ⊆ b.support) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
    (ha : a ∉ J) (hsq : (wall C longest b J a) ^ 2 = 1)
    (hpair : pairStabilizes C J ρ (wall C longest b J a))
    (hdeg : unequalRankOneDegrees C hgeo b J a hK ρ) :
    C.act w a ∈ Gamma C hgeo longest (C.imageSimple w J)
      (movedRho C hBN hroot w J (C.imageSimple w J) rfl ρ) := by
  obtain ⟨ha', hs', hp', hd'⟩ :=
    (wall_conditions_moving_iff C hBN hroot hgeo longest w J a hK ρ).mpr
      ⟨ha, hsq, hpair, hdeg⟩
  exact ⟨ha', movedBase C w b,
    rankOne_subset C w b J (C.imageSimple w J) rfl a hK, hs', hp', hd'⟩

end Feit.CarterMovingWallConditionsR15
