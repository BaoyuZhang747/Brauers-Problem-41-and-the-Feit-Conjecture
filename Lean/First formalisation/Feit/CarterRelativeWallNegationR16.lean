import Feit.CarterRelativeWallDisplacementR16
import Feit.CarterBaseRootCoefficientR16
import Feit.CarterAllBaseLongestConjugationR15
import Feit.CarterAdmissibleRelativeRootR15

/-! The actual admissible wall negates its distinguished quotient root.
Negativity is transported from the original base. Its nonzero quotient
coefficient is negative, and the actual wall-square equation forces it to
be minus one. The Gamma corollary uses its original witness unchanged. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallNegationR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterAllBaseLeviGeometryR15 CarterMovingParabolicR15
open CarterRelativeActionR14 CarterRelativeWallDisplacementR16

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem wall_negative (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support)
    (haJ : a ∉ J) : ¬ base.IsPos (C.act (wall C longest base J a) a) := by
  obtain ⟨w, hbase⟩ := CarterBaseTransitivityR15.exists_movedBase C base
  subst base
  let J0 := C.imageSimple w⁻¹ J
  let a0 := C.act w⁻¹ a
  have hforward : C.imageSimple w J0 = J := image_inverse C w J
  have ha0forward : C.act w a0 = a := by simp [a0, RootCoordinates.act]
  have hJa0 : insert a0 J0 ⊆ b.support := by
    have h := inverse_subset C (movedBase C w b) w rfl (insert a J) hJa
    simpa only [imageSimple_insert] using h
  have ha0J : a0 ∉ J0 := by
    intro h
    apply haJ
    have hm : C.act w a0 ∈ C.imageSimple w J0 := Finset.mem_map.mpr ⟨a0, h, rfl⟩
    rwa [hforward, ha0forward] at hm
  let first : StandardLongestChoices C :=
    { value := longest.value b
      in_subgroup := longest.in_subgroup b
      reverses := longest.reverses b }
  have hn : ¬ b.IsPos (C.act (wall C longest b J0 a0) a0) :=
    CarterRelativeWallSignR15.standardWall_negative C first J0
      ((Finset.subset_insert a0 J0).trans hJa0) a0
      (hJa0 (Finset.mem_insert_self a0 J0)) ha0J
  have hwall := CarterAllBaseLongestConjugationR15.wall_conjugate C longest b w J0 a0 hJa0
  rw [hforward, ha0forward] at hwall
  have hact : C.act (wall C longest (movedBase C w b) J a) a =
      C.act w (C.act (wall C longest b J0 a0) a0) := by
    rw [hwall, ← ha0forward]
    simp [RootCoordinates.act]
  intro hp
  rw [hact] at hp
  exact hn ((movedBase_isPos C w b _).mp hp)

theorem wall_root_in_extension (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support)
    (haJ : a ∉ J) (hstable : C.imageSimple (wall C longest base J a) J = J) :
    C.act (wall C longest base J a) a ∈ C.rootsIn (insert a J) ∧
      C.act (wall C longest base J a) a ∉ C.rootsIn J := by
  constructor
  · have hd := root_sub_mem_rootSpan C (insert a J) _
      (wall_mem_subsystem C longest base J a hJa) a
    have ha : P.root a ∈ C.rootSpan (insert a J) :=
      Submodule.subset_span ⟨a, Finset.mem_insert_self a J, rfl⟩
    change P.root (C.act (wall C longest base J a) a) ∈ C.rootSpan (insert a J)
    simpa only [sub_add_cancel] using (C.rootSpan (insert a J)).add_mem hd ha
  · intro h
    have hm := CarterMovingRootSpanR14.rootsIn_act_iff C J (wall C longest base J a) a
    rw [hstable] at hm
    exact CarterAdmissibleRelativeRootR15.root_not_mem_span C base J a haJ hJa (hm.mp h)

theorem wall_relativeRoot_neg (longest : SubsystemLongestChoices C)
    (base : P.Base) (J : Finset I) (a : I) (hJa : insert a J ⊆ base.support)
    (haJ : a ∉ J) (hstable : C.imageSimple (wall C longest base J a) J = J)
    (hsquare : (wall C longest base J a) ^ 2 = 1) :
    relativeEquiv C J (wall C longest base J a) hstable (relativeRoot C J a) =
      -relativeRoot C J a := by
  obtain ⟨hin, hout⟩ := wall_root_in_extension C longest base J a hJa haJ hstable
  obtain ⟨s, hs, he, hpos⟩ := CarterBaseRootCoefficientR16.relative_coefficient C base J
    ((Finset.subset_insert a J).trans hJa) a (hJa (Finset.mem_insert_self a J))
    (C.act (wall C longest base J a) a) hin hout
  have hnegative : s < 0 := lt_of_le_of_ne
    (le_of_not_gt (fun hp => wall_negative C longest base J a hJa haJ (hpos.mpr hp))) hs
  have hr := CarterAdmissibleRelativeRootR15.relativeRoot_ne_zero C base J a haJ hJa
  have hvalue : relativeEquiv C J (wall C longest base J a) hstable (relativeRoot C J a) =
      s • relativeRoot C J a := (relativeEquiv_root C J _ hstable a).trans he
  have hact : C.act (wall C longest base J a) (C.act (wall C longest base J a) a) = a := by
    have hm : wall C longest base J a * wall C longest base J a = 1 := by
      simpa only [pow_two] using hsquare
    have h := congrArg (fun w : D.W => C.act w a) hm
    simpa only [RootCoordinates.act, map_mul, Equiv.Perm.mul_apply, map_one,
      Equiv.Perm.one_apply] using h
  have hdouble : relativeEquiv C J (wall C longest base J a) hstable
      (relativeEquiv C J (wall C longest base J a) hstable (relativeRoot C J a)) =
      relativeRoot C J a := by
    rw [relativeEquiv_root, relativeEquiv_root, hact]
  rw [hvalue, map_smul, hvalue, smul_smul] at hdouble
  have hz : (s * s - 1) • relativeRoot C J a = 0 := by
    rw [sub_smul, one_smul, hdouble, sub_self]
  have hscalar : s * s - 1 = 0 := (smul_eq_zero.mp hz).resolve_right hr
  have hsneg : s = -1 := by nlinarith
  rw [hvalue, hsneg, neg_one_smul]

theorem gamma_reflection_witness (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C) (J : Finset I) {d : ℕ}
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (a : I)
    (ha : a ∈ Gamma C hgeo longest J ρ) :
    ∃ (base : P.Base) (hJa : insert a J ⊆ base.support)
      (hstable : C.imageSimple (wall C longest base J a) J = J),
      (wall C longest base J a) ^ 2 = 1 ∧
      relativeEquiv C J (wall C longest base J a) hstable (relativeRoot C J a) =
        -relativeRoot C J a ∧
      ∀ q : X ⧸ C.rootSpan J,
        relativeEquiv C J (wall C longest base J a) hstable q - q ∈
          Submodule.span ℚ {relativeRoot C J a} := by
  obtain ⟨haJ, base, hJa, hsquare, hpair, hdeg⟩ := ha
  exact ⟨base, hJa, hpair.1, hsquare,
    wall_relativeRoot_neg C longest base J a hJa haJ hpair.1 hsquare,
    wall_relativeEquiv_sub_mem_span C longest base J a hJa hpair.1⟩

end Feit.CarterRelativeWallNegationR16
