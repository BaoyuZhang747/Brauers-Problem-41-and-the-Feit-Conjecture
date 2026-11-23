import Feit.CarterMovedBaseLongestUniquenessR15
import Feit.CarterBaseTransitivityR15

/-! Longest elements and relative walls conjugate at every actual base.
The base transport is obtained from the proved positive-root minimization,
not from an additional chamber-transitivity or Gamma input. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAllBaseLongestConjugationR15
open CarterSplitRootCarrierR14 CarterTransportedBaseR15 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem reverser_conjugate (base : P.Base) (w : D.W)
    (J : Finset I) (hJ : J ⊆ base.support) (u v : D.W)
    (hu : u ∈ subsystem C J) (hv : v ∈ subsystem C (C.imageSimple w J))
    (huRev : ∀ a ∈ C.rootsIn J, base.IsPos a → ¬ base.IsPos (C.act u a))
    (hvRev : ∀ a ∈ C.rootsIn (C.imageSimple w J),
      (movedBase C w base).IsPos a → ¬ (movedBase C w base).IsPos (C.act v a)) :
    v = w * u * w⁻¹ := by
  have hback : w⁻¹ * v * w ∈ subsystem C J := by
    have h := conjugate_mem C w⁻¹ (C.imageSimple w J) v hv
    simpa only [inv_inv, imageSimple_inv] using h
  have hbackRev : ∀ a ∈ C.rootsIn J,
      base.IsPos a → ¬ base.IsPos (C.act (w⁻¹ * v * w) a) := by
    intro a ha hp hpositive
    have hm := (CarterMovingRootSpanR14.rootsIn_act_iff C J w a).mpr ha
    have hn := hvRev (C.act w a) hm ((movedBase_isPos C w base a).mpr hp)
    apply hn
    have h := (movedBase_isPos C w base (C.act (w⁻¹ * v * w) a)).mpr hpositive
    simpa [RootCoordinates.act] using h
  obtain ⟨z, hz⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  have heq : w⁻¹ * v * w = u :=
    CarterMovedBaseLongestUniquenessR15.reverser_unique C base z hz J hJ _ _
      hback hu hbackRev huRev
  have h := congrArg (fun s : D.W => w * s * w⁻¹) heq
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right,
    mul_inv_cancel, mul_one] using h

theorem longest_conjugate (longest : SubsystemLongestChoices C)
    (base : P.Base) (w : D.W) (J : Finset I) (hJ : J ⊆ base.support) :
    longest.value (movedBase C w base) (C.imageSimple w J) =
      w * longest.value base J * w⁻¹ :=
  reverser_conjugate C base w J hJ _ _ (longest.in_subgroup base J hJ)
    (longest.in_subgroup _ _ (CarterMovingParabolicR15.imageSimple_subset C w base J hJ))
    (longest.reverses base J hJ)
    (longest.reverses _ _ (CarterMovingParabolicR15.imageSimple_subset C w base J hJ))

theorem wall_conjugate (longest : SubsystemLongestChoices C)
    (base : P.Base) (w : D.W) (J : Finset I) (a : I)
    (hK : insert a J ⊆ base.support) :
    wall C longest (movedBase C w base) (C.imageSimple w J) (C.act w a) =
      w * wall C longest base J a * w⁻¹ := by
  rw [wall, ← CarterMovingParabolicR15.imageSimple_insert C w J a,
    longest_conjugate C longest base w (insert a J) hK,
    longest_conjugate C longest base w J (fun _ hx => hK (Finset.mem_insert_of_mem hx))]
  simp only [wall, mul_assoc, inv_mul_cancel_left]

end Feit.CarterAllBaseLongestConjugationR15
