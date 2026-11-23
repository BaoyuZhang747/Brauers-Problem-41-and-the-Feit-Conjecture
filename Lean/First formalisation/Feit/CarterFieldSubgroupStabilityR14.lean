import Feit.CarterSplitRootCarrierR14

/-! WORK proof draft. Derived from the actual field action on root parameters.
No root-factorization, cardinality, Gamma, or gallery identity is assumed here.
The selected carrier parent is currently blocked by a missing Mathlib artifact;
this child is uninstalled and unsubmitted. -/
noncomputable section
open scoped Classical

namespace Feit.CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

namespace FieldAction

/-- The original field automorphism preserves each literal derived root group. -/
theorem rootGroup_map (a : I) :
    (C.rootGroup a).map F.phi.toMonoidHom = C.rootGroup a := by
  rw [← pin.range_eq a]
  ext g
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    refine ⟨Multiplicative.ofAdd (F.sigma (Multiplicative.toAdd t)), ?_⟩
    exact (F.on_root_parameters a (Multiplicative.toAdd t)).symm
  · rintro ⟨t, rfl⟩
    refine ⟨pin.x a (Multiplicative.ofAdd (F.sigma.symm (Multiplicative.toAdd t))),
      ⟨_, rfl⟩, ?_⟩
    simpa using F.on_root_parameters a (F.sigma.symm (Multiplicative.toAdd t))

/-- No positivity or finiteness condition on the selected root subset is needed. -/
theorem generatedRoots_map (A : Set I) :
    (C.generatedRoots A).map F.phi.toMonoidHom = C.generatedRoots A := by
  simp only [RootCoordinates.generatedRoots, Subgroup.map_iSup, rootGroup_map F]

theorem levi_map (J : Finset I) :
    (C.levi J).map F.phi.toMonoidHom = C.levi J := by
  simp only [RootCoordinates.levi, Subgroup.map_sup, F.fixes_torus,
    generatedRoots_map F]

theorem radical_map (base : P.Base) (J : Finset I) :
    (C.radical base J).map F.phi.toMonoidHom = C.radical base J := by
  exact generatedRoots_map F _

theorem parabolic_map (base : P.Base) (J : Finset I) :
    (C.parabolic base J).map F.phi.toMonoidHom = C.parabolic base J := by
  simp only [RootCoordinates.parabolic, Subgroup.map_sup, levi_map F, radical_map F]

theorem localRadical_map (base : P.Base) (J K : Finset I) :
    (localRadical C base J K).map F.phi.toMonoidHom = localRadical C base J K := by
  rw [localRadical, Subgroup.map_inf _ _ _ F.phi.injective,
    radical_map F, levi_map F]

theorem localParabolic_map (base : P.Base) (J K : Finset I) :
    (localParabolic C base J K).map F.phi.toMonoidHom =
      localParabolic C base J K := by
  rw [localParabolic, Subgroup.map_sup, levi_map F, localRadical_map F]

end FieldAction
end Feit.CarterSplitRootCarrierR14
