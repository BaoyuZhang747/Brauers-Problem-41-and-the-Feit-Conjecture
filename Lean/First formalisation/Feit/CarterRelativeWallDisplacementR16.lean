import Feit.CarterLongestConjugationR15
import Feit.CarterRelativeActionR14

/-! A generated root subsystem moves every vector only inside its root span.
For an actual stable relative wall, its action on the original quotient has
displacement in the line of the distinguished relative root. No reflection
coefficient or relative root-system identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallDisplacementR16
open CarterSplitRootCarrierR14 CarterLongestConjugationR15 CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem action_sub_mem_rootSpan (J : Finset I) (w : D.W)
    (hw : w ∈ subsystem C J) (x : X) :
    (C.rootWeyl w) • x - x ∈ C.rootSpan J := by
  have h : ∀ y : X, (C.rootWeyl w) • y - y ∈ C.rootSpan J := by
    refine Subgroup.closure_induction (p := fun v _ =>
      ∀ y : X, (C.rootWeyl v) • y - y ∈ C.rootSpan J) ?_ ?_ ?_ ?_ hw
    · rintro v ⟨i, hi, rfl⟩ y
      rw [MulEquiv.apply_symm_apply]
      change P.reflection i y - y ∈ C.rootSpan J
      rw [P.reflection_apply]
      have hr : P.root i ∈ C.rootSpan J := Submodule.subset_span ⟨i, hi, rfl⟩
      convert (C.rootSpan J).neg_mem ((C.rootSpan J).smul_mem (P.coroot' i y) hr) using 1 <;> abel
    · intro y
      simpa only [map_one, one_smul, sub_self] using (C.rootSpan J).zero_mem
    · intro u v _ _ hu hv y
      have hs := (C.rootSpan J).add_mem (hu ((C.rootWeyl v) • y)) (hv y)
      simpa only [map_mul, mul_smul, sub_add_sub_cancel] using hs
    · intro u _ hu y
      have hs := (C.rootSpan J).neg_mem (hu ((C.rootWeyl u⁻¹) • y))
      simpa only [map_inv, smul_smul, mul_inv_cancel, one_smul, neg_sub] using hs
  exact h x

theorem root_sub_mem_rootSpan (J : Finset I) (w : D.W)
    (hw : w ∈ subsystem C J) (a : I) :
    P.root (C.act w a) - P.root a ∈ C.rootSpan J := by
  simpa only [P.weylGroup_apply_root, RootCoordinates.act] using
    action_sub_mem_rootSpan C J w hw (P.root a)

theorem mkQ_insert_mem_span (J : Finset I) (a : I) (x : X)
    (hx : x ∈ C.rootSpan (insert a J)) :
    (C.rootSpan J).mkQ x ∈ Submodule.span ℚ {relativeRoot C J a} := by
  have hm : C.rootSpan (insert a J) ≤
      Submodule.comap (C.rootSpan J).mkQ (Submodule.span ℚ {relativeRoot C J a}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change (C.rootSpan J).mkQ (P.root i) ∈ Submodule.span ℚ {relativeRoot C J a}
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Submodule.subset_span (by simp [relativeRoot])
    · have hz : (C.rootSpan J).mkQ (P.root i) = 0 :=
        (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr
          (Submodule.subset_span ⟨i, hi, rfl⟩)
      rw [hz]
      exact Submodule.zero_mem _
  exact hm hx

theorem relativeEquiv_sub_mem_span (J : Finset I) (a : I) (w : D.W)
    (hw : w ∈ subsystem C (insert a J)) (hstable : C.imageSimple w J = J)
    (q : X ⧸ C.rootSpan J) :
    relativeEquiv C J w hstable q - q ∈ Submodule.span ℚ {relativeRoot C J a} := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro x
  change (C.rootSpan J).mkQ ((C.rootWeyl w) • x) - (C.rootSpan J).mkQ x ∈ _
  rw [← map_sub]
  exact mkQ_insert_mem_span C J a _ (action_sub_mem_rootSpan C (insert a J) w hw x)

theorem wall_mem_subsystem (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support) :
    wall C longest base J a ∈ subsystem C (insert a J) := by
  have hsub : subsystem C J ≤ subsystem C (insert a J) := by
    apply Subgroup.closure_mono
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_insert_of_mem hi, rfl⟩
  exact (subsystem C (insert a J)).mul_mem (longest.in_subgroup base _ hJa)
    (hsub (longest.in_subgroup base J ((Finset.subset_insert a J).trans hJa)))

theorem wall_relativeEquiv_sub_mem_span (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support)
    (hstable : C.imageSimple (wall C longest base J a) J = J)
    (q : X ⧸ C.rootSpan J) :
    relativeEquiv C J (wall C longest base J a) hstable q - q ∈
      Submodule.span ℚ {relativeRoot C J a} :=
  relativeEquiv_sub_mem_span C J a _ (wall_mem_subsystem C longest base J a hJa) hstable q

theorem wall_relativeEquiv_root_sub_mem_span (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support)
    (hstable : C.imageSimple (wall C longest base J a) J = J) (z : I) :
    relativeRoot C J (C.act (wall C longest base J a) z) - relativeRoot C J z ∈
      Submodule.span ℚ {relativeRoot C J a} := by
  simpa only [relativeEquiv_root] using
    wall_relativeEquiv_sub_mem_span C longest base J a hJa hstable (relativeRoot C J z)

end Feit.CarterRelativeWallDisplacementR16
