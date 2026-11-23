import Feit.CarterLongestSimpleImageR15
import Feit.CarterLongestConjugationR15

/-! The inverse of an actual standard relative wall is the standard relative
wall at its actual moved simple set. The missing simple root is constructed
by opposition in the same larger subsystem; inverse-wall data is not input. -/

noncomputable section
open scoped Classical
namespace Feit.CarterRelativeWallInverseR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeWallSignR15 CarterLongestUniquenessR15
open CarterLongestSimpleImageR15 CarterLongestConjugationR15
open CarterMovingRootSpanR14 CarterGalleryRootCertificatesR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def negativeRoot (a : I) : I := P.reflectionPerm a a

theorem negativeRoot_involutive (a : I) :
    negativeRoot (P := P) (negativeRoot (P := P) a) = a := by
  apply P.root.injective
  change P.root (P.reflectionPerm (P.reflectionPerm a a) (P.reflectionPerm a a)) = P.root a
  rw [P.root_reflectionPerm, P.reflection_apply_self,
    P.root_reflectionPerm, P.reflection_apply_self, neg_neg]

theorem act_negativeRoot (w : D.W) (a : I) :
    C.act w (negativeRoot (P := P) a) = negativeRoot (P := P) (C.act w a) :=
  CarterGalleryRootCertificatesR14.rootAction_reflected_self P C.rootWeyl w a

def opposition (longest : StandardLongestChoices C) (J : Finset I) (a : I) : I :=
  negativeRoot (P := P) (C.act (longest.value J) a)

theorem opposition_mem (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ J) :
    opposition C longest J a ∈ J :=
  longest_negative_simple C longest J hJ a ha

theorem opposition_involutive (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) :
    opposition C longest J (opposition C longest J a) = a := by
  change negativeRoot (P := P) (C.act (longest.value J)
    (negativeRoot (P := P) (C.act (longest.value J) a))) = a
  rw [act_negativeRoot, negativeRoot_involutive]
  have h : C.act (longest.value J)⁻¹ (C.act (longest.value J) a) = a := by
    simp [RootCoordinates.act]
  rwa [longest_inv C longest J hJ] at h

theorem standardWall_act_opposition (longest : StandardLongestChoices C)
    (J : Finset I) (a z : I) :
    C.act (standardWall C longest J a) z =
      opposition C longest (insert a J) (opposition C longest J z) := by
  symm
  change negativeRoot (P := P) (C.act (longest.value (insert a J))
    (negativeRoot (P := P) (C.act (longest.value J) z))) = _
  rw [act_negativeRoot, negativeRoot_involutive]
  simp only [standardWall, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]

theorem standardWall_image_subset_larger (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    C.imageSimple (standardWall C longest J a) J ⊆ insert a J := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
  change C.act (standardWall C longest J a) i ∈ insert a J
  rw [standardWall_act_opposition]
  exact opposition_mem C longest (insert a J) (Finset.insert_subset ha hJ) _
    (Finset.mem_insert_of_mem (opposition_mem C longest J hJ i hi))

/-- The omitted root and the larger simple set are derived from the original
wall, without a chosen inverse-wall witness. -/
theorem standardWall_missing_root (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J) :
    let J' := C.imageSimple (standardWall C longest J a) J
    let a' := opposition C longest (insert a J) a
    a' ∈ b.support ∧ a' ∉ J' ∧ insert a' J' = insert a J := by
  dsimp only
  have hK : insert a J ⊆ b.support := Finset.insert_subset ha hJ
  have ha' := opposition_mem C longest (insert a J) hK a (Finset.mem_insert_self a J)
  have hnot : opposition C longest (insert a J) a ∉
      C.imageSimple (standardWall C longest J a) J := by
    intro h
    obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h
    change C.act (standardWall C longest J a) i =
      opposition C longest (insert a J) a at heq
    rw [standardWall_act_opposition] at heq
    have hinj := Function.Involutive.injective
      (opposition_involutive C longest (insert a J) hK)
    have hi' : opposition C longest J i = a := hinj heq
    exact haJ (hi' ▸ opposition_mem C longest J hJ i hi)
  refine ⟨hK ha', hnot, ?_⟩
  apply Finset.eq_of_subset_of_card_le
    (Finset.insert_subset ha' (standardWall_image_subset_larger C longest J hJ a ha))
  rw [Finset.card_insert_of_notMem haJ, Finset.card_insert_of_notMem hnot]
  simp only [RootCoordinates.imageSimple, Finset.card_map, le_refl]

theorem longest_positive_iff (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ C.rootsIn J) :
    b.IsPos (C.act (longest.value J) a) ↔ ¬ b.IsPos a := by
  constructor
  · intro hp hpa
    exact longest.reverses J hJ a ha hpa hp
  · intro hn
    have hnegmem : negativeRoot (P := P) a ∈ C.rootsIn J := by
      change P.root (P.reflectionPerm a a) ∈ C.rootSpan J
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      exact (C.rootSpan J).neg_mem ha
    have hnegpos := (reflected_self_pos_iff P b a).mpr hn
    have hnot := longest.reverses J hJ _ hnegmem hnegpos
    rw [act_negativeRoot] at hnot
    by_contra h
    exact hnot ((reflected_self_pos_iff P b _).mpr h)

theorem standardWall_positive_iff (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support)
    (z : I) (hz : z ∈ C.rootsIn J) :
    b.IsPos (C.act (standardWall C longest J a) z) ↔ b.IsPos z := by
  have hjz : C.act (longest.value J) z ∈ C.rootsIn J :=
    ((closure_preserves C J hJ _ (longest.in_subgroup J hJ)).1
      J (fun _ h => h) z).mpr hz
  have hspan : C.rootSpan J ≤ C.rootSpan (insert a J) :=
    Submodule.span_mono (Set.image_mono (by
      intro i hi
      exact Finset.mem_insert_of_mem hi))
  have hkz : C.act (longest.value J) z ∈ C.rootsIn (insert a J) := hspan hjz
  have hm : C.act (standardWall C longest J a) z =
      C.act (longest.value (insert a J)) (C.act (longest.value J) z) := by
    simp only [standardWall, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply]
  rw [hm, longest_positive_iff C longest (insert a J) (Finset.insert_subset ha hJ) _ hkz,
    longest_positive_iff C longest J hJ z hz, not_not]

theorem standardWall_conjugate_longest (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    let t := standardWall C longest J a
    t * longest.value J * t⁻¹ = longest.value (C.imageSimple t J) := by
  dsimp only
  let t := standardWall C longest J a
  let J' := C.imageSimple t J
  have hJ' : J' ⊆ b.support := standardWall_imageSimple_subset C longest J hJ a ha
  have hmem : t * longest.value J * t⁻¹ ∈ subsystem C J' :=
    conjugate_mem C t J _ (longest.in_subgroup J hJ)
  apply reverser_unique C J' hJ' _ _ hmem (longest.in_subgroup J' hJ')
    ?_ (longest.reverses J' hJ')
  intro z hz hp hpositive
  let y := C.act t⁻¹ z
  have hcancel : C.act t y = z := by simp [y, RootCoordinates.act]
  have hy : y ∈ C.rootsIn J :=
    (rootsIn_act_iff C J t y).mp (by rwa [hcancel])
  have hyp : b.IsPos y :=
    (standardWall_positive_iff C longest J hJ a ha y hy).mp (by rwa [hcancel])
  have hmid : C.act (longest.value J) y ∈ C.rootsIn J :=
    ((closure_preserves C J hJ _ (longest.in_subgroup J hJ)).1
      J (fun _ h => h) y).mpr hy
  apply longest.reverses J hJ y hy hyp
  apply (standardWall_positive_iff C longest J hJ a ha _ hmid).mp
  simpa only [t, y, RootCoordinates.act, map_mul, Equiv.Perm.mul_apply] using hpositive

/-- The same larger subsystem gives the actual inverse relative wall. -/
theorem standardWall_inverse (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) (a : I)
    (ha : a ∈ b.support) (haJ : a ∉ J) :
    (standardWall C longest J a)⁻¹ =
      standardWall C longest (C.imageSimple (standardWall C longest J a) J)
        (opposition C longest (insert a J) a) := by
  have hK : insert a J ⊆ b.support := Finset.insert_subset ha hJ
  have hset := (standardWall_missing_root C longest J hJ a ha haJ).2.2
  have hconj := standardWall_conjugate_longest C longest J hJ a ha
  dsimp only at hconj
  have hproduct : standardWall C longest J a * longest.value J =
      longest.value (insert a J) := by
    have hJJ : longest.value J * longest.value J = 1 := by
      simpa only [pow_two] using longest_square C longest J hJ
    rw [standardWall, mul_assoc, hJJ, mul_one]
  rw [hproduct] at hconj
  have h := congrArg (fun z : D.W => (longest.value (insert a J))⁻¹ * z) hconj
  simp only [inv_mul_cancel_left] at h
  rw [longest_inv C longest (insert a J) hK] at h
  change _ = longest.value (insert (opposition C longest (insert a J) a)
      (C.imageSimple (standardWall C longest J a) J)) *
    longest.value (C.imageSimple (standardWall C longest J a) J)
  rw [hset]
  exact h

end Feit.CarterRelativeWallInverseR15
