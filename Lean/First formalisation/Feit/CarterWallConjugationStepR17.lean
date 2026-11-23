import Feit.CarterWallConjugationLengthR17
import Feit.CarterRelativeWallNegationR16

/-! A shorter actual admissible wall, obtained by conjugation with an original
relative wall. This is one constructed step, not a supplied adapted gallery. -/
noncomputable section
open scoped Classical
namespace Feit.CarterWallConjugationStepR17
open CarterSplitRootCarrierR14 CarterTransportedBaseR15
open CarterOffGammaRawReverseR15 CarterAdditiveGalleryR15
open CarterRelativeWallDisplacementR16 CarterLongestConjugationR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_step (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support)
    (hapos : b.IsPos a) (hanot : a ∉ b.support)
    (hstable : C.imageSimple (wall C longest base J a) J = J)
    (hsquare : (wall C longest base J a) ^ 2 = 1) :
    ∃ beta : I, beta ∈ b.support ∧ beta ∉ J ∧
      let t := wall C longest b J beta
      let K := C.imageSimple t J
      let a' := C.act t a
      let base' := movedBase C t base
      let w' := wall C longest base' K a'
      K ⊆ b.support ∧ a' ∉ K ∧ insert a' K ⊆ base'.support ∧ b.IsPos a' ∧
        C.imageSimple w' K = K ∧ w' ^ 2 = 1 ∧
        w' = t * wall C longest base J a * t⁻¹ ∧
        C.coxeter.length w' + 2 * C.coxeter.length t =
          C.coxeter.length (wall C longest base J a) ∧
        C.coxeter.length w' < C.coxeter.length (wall C longest base J a) := by
  let w := wall C longest base J a
  have hwne : w ≠ 1 := by
    intro hw
    have hn := CarterRelativeWallNegationR16.wall_negative C longest base J a hadapted haJ
    change ¬ base.IsPos (C.act w a) at hn
    apply hn
    simpa [hw, RootCoordinates.act] using
      base.isPos_of_mem_support (hadapted (Finset.mem_insert_self a J))
  obtain ⟨beta, hb, hbJ, hn⟩ :=
    CarterRelativeWallDescentR15.exists_outside_descent C J J hJ w hwne hstable
  let t := wall C longest b J beta
  let K := C.imageSimple t J
  let a' := C.act t a
  let base' := movedBase C t base
  let w' := wall C longest base' K a'
  have hK : K ⊆ b.support :=
    CarterLongestSimpleImageR15.standardWall_imageSimple_subset C
      (standardLongest C longest) J hJ beta hb
  have ha'K : a' ∉ K := by
    intro hm
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp hm
    have hai : i = a := (C.act t).injective heq
    exact haJ (hai ▸ hi)
  have hnew : insert a' K ⊆ base'.support := by
    have hh := CarterMovingParabolicR15.imageSimple_subset C t base (insert a J) hadapted
    simpa only [CarterMovingParabolicR15.imageSimple_insert] using hh
  have haout := CarterAdmissibleRankOneSupportR17.admissible_not_mem_rankOne C
    base J hJ a beta haJ hadapted hapos hanot hb hbJ
  have hpos : b.IsPos a' :=
    ((CarterRelativeWallSignR15.closure_preserves C (insert beta J)
      (Finset.insert_subset hb hJ) t
      (wall_mem_subsystem C longest b J beta (Finset.insert_subset hb hJ))).2
        a haout).mpr hapos
  have heq : w' = t * w * t⁻¹ :=
    CarterAllBaseLongestConjugationR15.wall_conjugate C longest base t J a hadapted
  have hstable' : C.imageSimple w' K = K := by
    rw [heq]
    change C.imageSimple (t * w * t⁻¹) (C.imageSimple t J) = C.imageSimple t J
    rw [imageSimple_mul, imageSimple_inv, imageSimple_mul, hstable]
  have hsquare' : w' ^ 2 = 1 := by
    rw [heq]
    calc
      (t * w * t⁻¹) ^ 2 = t * w ^ 2 * t⁻¹ := by
        simp only [pow_two, mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [hsquare]; simp
  have hlength := CarterWallConjugationLengthR17.length_conjugate_add C longest
    base J hJ a beta haJ hadapted hapos hanot hstable hsquare hb hbJ hn
  change C.coxeter.length (t * w * t⁻¹) + 2 * C.coxeter.length t =
    C.coxeter.length w ∧ 0 < C.coxeter.length t at hlength
  have hlen : C.coxeter.length w' + 2 * C.coxeter.length t = C.coxeter.length w := by
    rw [heq]
    exact hlength.1
  have hlt : C.coxeter.length w' < C.coxeter.length w := by omega
  exact ⟨beta, hb, hbJ, hK, ha'K, hnew, hpos, hstable', hsquare', heq, hlen, hlt⟩

end Feit.CarterWallConjugationStepR17
