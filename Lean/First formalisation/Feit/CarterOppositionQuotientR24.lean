import Feit.CarterGammaLengthSignR17

/-! The literal opposition element w0*wJ stabilizes the original simple set
and acts as minus one on relative roots. The only extra hypothesis is the
manuscript's explicit action w0=-1 on original root vectors. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOppositionQuotientR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def opposition (longest : StandardLongestChoices C) (J : Finset I) : D.W :=
  C.longest * longest.value J

variable (longest : StandardLongestChoices C) (J : Finset I)
  (hJ : J ⊆ b.support)
  (hminus : ∀ a : I, P.root (C.act C.longest a) = -P.root a)

include hJ hminus in
theorem opposition_imageSimple : C.imageSimple (opposition C longest J) J = J := by
  have hsub : C.imageSimple (opposition C longest J) J ⊆ J := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    change C.act (opposition C longest J) i ∈ J
    have hm : C.act (opposition C longest J) i =
        C.act C.longest (C.act (longest.value J) i) := by
      simp only [opposition, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
    rw [hm]
    have he : C.act C.longest (C.act (longest.value J) i) =
        P.reflectionPerm (C.act (longest.value J) i) (C.act (longest.value J) i) := by
      apply P.root.injective
      rw [hminus, P.root_reflectionPerm, P.reflection_apply_self]
    rw [he]
    exact CarterLongestSimpleImageR15.longest_negative_simple C longest J hJ i hi
  apply Finset.eq_of_subset_of_card_le hsub
  simp only [RootCoordinates.imageSimple, Finset.card_map, le_refl]

include hJ hminus in
theorem opposition_relativeRoot (a : I) :
    relativeRoot C J (C.act (opposition C longest J) a) = -relativeRoot C J a := by
  have hspan := CarterRelativeWallDisplacementR16.root_sub_mem_rootSpan C J
    (longest.value J) (longest.in_subgroup J hJ) a
  have hquot : (C.rootSpan J).mkQ (P.root (C.act (longest.value J) a)) =
      (C.rootSpan J).mkQ (P.root a) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero (C.rootSpan J)).mpr hspan
  have hm : C.act (opposition C longest J) a =
      C.act C.longest (C.act (longest.value J) a) := by
    simp only [opposition, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  rw [hm]
  change (C.rootSpan J).mkQ (P.root (C.act C.longest (C.act (longest.value J) a))) =
    -(C.rootSpan J).mkQ (P.root a)
  rw [hminus, map_neg, hquot]

include hJ hminus in
theorem opposition_relativeEquiv_root (a : I) :
    relativeEquiv C J (opposition C longest J)
        (opposition_imageSimple C longest J hJ hminus) (relativeRoot C J a) =
      -relativeRoot C J a := by
  rw [relativeEquiv_root]
  exact opposition_relativeRoot C longest J hJ hminus a

end Feit.CarterOppositionQuotientR24
