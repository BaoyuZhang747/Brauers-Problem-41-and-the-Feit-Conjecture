import Feit.CarterWallConjugationStepR17
import Feit.CarterSharedSimpleLongestR17

/-! Construct an original-simple representative of an actual admissible wall
by strict conjugation descent. The cumulative length formula is derived from
triangle inequalities and the exact length decrement at each step. -/
noncomputable section
open scoped Classical
namespace Feit.CarterWallConjugationDescentR17
open CarterSplitRootCarrierR14 CarterTransportedBaseR15 CarterAdditiveGalleryR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_standard_conjugate (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (haJ : a ∉ J) (hadapted : insert a J ⊆ base.support) (hapos : b.IsPos a)
    (hstable : C.imageSimple (wall C longest base J a) J = J)
    (hsquare : (wall C longest base J a) ^ 2 = 1) :
    ∃ u : D.W, C.imageSimple u J ⊆ b.support ∧ C.act u a ∈ b.support ∧
      C.act u a ∉ C.imageSimple u J ∧
      wall C longest base J a =
        u⁻¹ * wall C longest b (C.imageSimple u J) (C.act u a) * u ∧
      C.coxeter.length (wall C longest base J a) =
        C.coxeter.length (wall C longest b (C.imageSimple u J) (C.act u a)) +
          2 * C.coxeter.length u := by
  let result (base : P.Base) (J : Finset I) (a : I) : Prop :=
    ∃ u : D.W, C.imageSimple u J ⊆ b.support ∧ C.act u a ∈ b.support ∧
      C.act u a ∉ C.imageSimple u J ∧
      wall C longest base J a =
        u⁻¹ * wall C longest b (C.imageSimple u J) (C.act u a) * u ∧
      C.coxeter.length (wall C longest base J a) =
        C.coxeter.length (wall C longest b (C.imageSimple u J) (C.act u a)) +
          2 * C.coxeter.length u
  have aux : ∀ n : ℕ, ∀ (base : P.Base) (J : Finset I) (a : I),
      J ⊆ b.support → a ∉ J → insert a J ⊆ base.support → b.IsPos a →
      C.imageSimple (wall C longest base J a) J = J →
      (wall C longest base J a) ^ 2 = 1 →
      C.coxeter.length (wall C longest base J a) = n → result base J a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro base J a hJ haJ hadapted hapos hstable hsquare hn
      by_cases ha : a ∈ b.support
      · have heq := CarterSharedSimpleLongestR17.wall_eq_of_shared_support C longest
          base J a (Finset.insert_subset ha hJ) hadapted
        have himage : C.imageSimple 1 J = J := by
          ext i
          simp [RootCoordinates.imageSimple, RootCoordinates.act]
        have hact : C.act 1 a = a := by simp [RootCoordinates.act]
        refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [himage] using hJ
        · simpa only [hact] using ha
        · simpa only [himage, hact] using haJ
        · simpa only [himage, hact, inv_one, one_mul, mul_one] using heq
        · simpa only [himage, hact, C.coxeter.length_one, Nat.mul_zero, Nat.add_zero]
            using congrArg C.coxeter.length heq
      · obtain ⟨beta, hb, hbJ, hstep⟩ := CarterWallConjugationStepR17.exists_step
          C longest base J hJ a haJ hadapted hapos ha hstable hsquare
        let t := wall C longest b J beta
        let K := C.imageSimple t J
        let a' := C.act t a
        let base' := movedBase C t base
        let w' := wall C longest base' K a'
        change K ⊆ b.support ∧ a' ∉ K ∧ insert a' K ⊆ base'.support ∧ b.IsPos a' ∧
          C.imageSimple w' K = K ∧ w' ^ 2 = 1 ∧
          w' = t * wall C longest base J a * t⁻¹ ∧
          C.coxeter.length w' + 2 * C.coxeter.length t =
            C.coxeter.length (wall C longest base J a) ∧
          C.coxeter.length w' < C.coxeter.length (wall C longest base J a) at hstep
        obtain ⟨hK, haK, hnew, hp, hs, hq, heq, hlen, hlt⟩ := hstep
        obtain ⟨v, hvK, hva, hvaK, hvconj, hvlen⟩ := ih (C.coxeter.length w')
          (by omega) base' K a' hK haK hnew hp hs hq rfl
        let V := wall C longest b (C.imageSimple v K) (C.act v a')
        have himage : C.imageSimple (v * t) J = C.imageSimple v K :=
          imageSimple_mul C v t J
        have hact : C.act (v * t) a = C.act v a' := by
          simp only [a', RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
        have hconj : wall C longest base J a = (v * t)⁻¹ * V * (v * t) := by
          have hh := congrArg (fun s : D.W => t⁻¹ * s * t) hvconj
          change t⁻¹ * w' * t = t⁻¹ * (v⁻¹ * V * v) * t at hh
          rw [heq] at hh
          simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left,
            mul_inv_cancel_right, inv_mul_cancel, mul_one] using hh
        have hu_le := C.coxeter.length_mul_le v t
        have hw_le : C.coxeter.length (wall C longest base J a) ≤
            C.coxeter.length V + 2 * C.coxeter.length (v * t) := by
          rw [hconj]
          have h₁ := C.coxeter.length_mul_le ((v * t)⁻¹ * V) (v * t)
          have h₂ := C.coxeter.length_mul_le (v * t)⁻¹ V
          rw [C.coxeter.length_inv] at h₂
          omega
        have hfinal : C.coxeter.length (wall C longest base J a) =
            C.coxeter.length V + 2 * C.coxeter.length (v * t) := by
          change C.coxeter.length w' = C.coxeter.length V + 2 * C.coxeter.length v at hvlen
          omega
        refine ⟨v * t, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [himage] using hvK
        · simpa only [hact] using hva
        · simpa only [himage, hact] using hvaK
        · simpa only [himage, hact] using hconj
        · simpa only [himage, hact] using hfinal
  exact aux _ base J a hJ haJ hadapted hapos hstable hsquare rfl

end Feit.CarterWallConjugationDescentR17
