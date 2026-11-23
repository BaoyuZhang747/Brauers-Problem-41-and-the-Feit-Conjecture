import Feit.CarterMovingRootGroupsR15
import Feit.CarterTransportedBaseR15

/-! Actual radicals and full/local parabolics under the original Weyl lift.
The moved base is constructed and the original root-group correspondence
remains explicit. No parabolic or Gamma covariance is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingParabolicR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem imageSimple_insert (w : D.W) (J : Finset I) (a : I) :
    C.imageSimple w (insert a J) = insert (C.act w a) (C.imageSimple w J) := by
  simp only [RootCoordinates.imageSimple, Finset.map_insert, Equiv.coe_toEmbedding]

theorem imageSimple_subset (w : D.W) (base : P.Base) (J : Finset I)
    (hJ : J ⊆ base.support) :
    C.imageSimple w J ⊆ (movedBase C w base).support := by
  rw [movedBase_support]
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
  exact Finset.mem_map.mpr ⟨z, hJ hz, rfl⟩

theorem positiveOutside_image (w : D.W) (base : P.Base) (J : Finset I) :
    C.act w '' {a | base.IsPos a ∧ a ∉ C.rootsIn J} =
      {a | (movedBase C w base).IsPos a ∧ a ∉ C.rootsIn (C.imageSimple w J)} := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(movedBase_isPos C w base z).mpr hz.1,
      fun h => hz.2 ((CarterMovingRootSpanR14.rootsIn_act_iff C J w z).mp h)⟩
  · intro ha
    change (movedBase C w base).IsPos a ∧ a ∉ C.rootsIn (C.imageSimple w J) at ha
    refine ⟨(C.act w).symm a, ?_, (C.act w).apply_symm_apply a⟩
    have ha' : (movedBase C w base).IsPos (C.act w ((C.act w).symm a)) ∧
        C.act w ((C.act w).symm a) ∉ C.rootsIn (C.imageSimple w J) := by
      simpa only [Equiv.apply_symm_apply] using ha
    exact ⟨(movedBase_isPos C w base _).mp ha'.1,
      fun h => ha'.2 ((CarterMovingRootSpanR14.rootsIn_act_iff C J w _).mpr h)⟩

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem radical_conjugate (w : D.W) (base : P.Base) (J : Finset I) :
    C.conjugate (C.representative w) (C.radical base J) =
      C.radical (movedBase C w base) (C.imageSimple w J) := by
  change C.conjugate (C.representative w)
    (C.generatedRoots {a | base.IsPos a ∧ a ∉ C.rootsIn J}) = _
  rw [generatedRoots_conjugate C hBN hroot, positiveOutside_image]
  rfl

include hBN hroot in
theorem parabolic_conjugate (w : D.W) (base : P.Base) (J : Finset I) :
    C.conjugate (C.representative w) (C.parabolic base J) =
      C.parabolic (movedBase C w base) (C.imageSimple w J) := by
  change (C.levi J ⊔ C.radical base J).map
    (MulAut.conj (C.representative w)).toMonoidHom = _
  rw [Subgroup.map_sup]
  change C.conjugate (C.representative w) (C.levi J) ⊔
    C.conjugate (C.representative w) (C.radical base J) = _
  rw [levi_conjugate C hBN hroot, radical_conjugate C hBN hroot]
  rfl

include hBN hroot in
theorem localRadical_conjugate (w : D.W) (base : P.Base) (J K : Finset I) :
    C.conjugate (C.representative w) (localRadical C base J K) =
      localRadical C (movedBase C w base) (C.imageSimple w J) (C.imageSimple w K) := by
  change (C.radical base J ⊓ C.levi K).map
    (MulAut.conj (C.representative w)).toMonoidHom = _
  rw [Subgroup.map_inf _ _ _ (MulAut.conj (C.representative w)).injective]
  change C.conjugate (C.representative w) (C.radical base J) ⊓
    C.conjugate (C.representative w) (C.levi K) = _
  rw [radical_conjugate C hBN hroot, levi_conjugate C hBN hroot]
  rfl

include hBN hroot in
theorem localParabolic_conjugate (w : D.W) (base : P.Base) (J K : Finset I) :
    C.conjugate (C.representative w) (localParabolic C base J K) =
      localParabolic C (movedBase C w base) (C.imageSimple w J) (C.imageSimple w K) := by
  change (C.levi J ⊔ localRadical C base J K).map
    (MulAut.conj (C.representative w)).toMonoidHom = _
  rw [Subgroup.map_sup]
  change C.conjugate (C.representative w) (C.levi J) ⊔
    C.conjugate (C.representative w) (localRadical C base J K) = _
  rw [levi_conjugate C hBN hroot, localRadical_conjugate C hBN hroot]
  rfl

end Feit.CarterMovingParabolicR15
