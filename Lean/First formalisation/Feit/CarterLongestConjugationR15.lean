import Feit.CarterLongestUniquenessR15
import Feit.CarterTransportedBaseR15
import Feit.CarterMovingRootSpanR14

/-! Conjugation of an original-base subsystem longest into the actual moved
base. The moved reverser is pulled back and compared by proved uniqueness.
This does not assert uniqueness at an arbitrary unrelated base. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLongestConjugationR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterTransportedBaseR15 CarterMovingRootSpanR14 CarterLongestUniquenessR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def subsystem (J : Finset I) : Subgroup D.W :=
  Subgroup.closure {v | ∃ a ∈ J,
    v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)}

theorem imageSimple_inv (w : D.W) (J : Finset I) :
    C.imageSimple w⁻¹ (C.imageSimple w J) = J := by
  have hcancel (a : I) : C.act w⁻¹ (C.act w a) = a := by
    simp [RootCoordinates.act]
  ext a
  constructor
  · intro ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    change C.act w⁻¹ (C.act w i) ∈ J
    rwa [hcancel]
  · intro ha
    exact Finset.mem_map.mpr ⟨C.act w a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      hcancel a⟩

theorem conjugate_mem (w : D.W) (J : Finset I) (u : D.W)
    (hu : u ∈ subsystem C J) :
    w * u * w⁻¹ ∈ subsystem C (C.imageSimple w J) := by
  refine Subgroup.closure_induction (p := fun u _ =>
    w * u * w⁻¹ ∈ subsystem C (C.imageSimple w J)) ?_ ?_ ?_ ?_ hu
  · rintro v ⟨a, ha, rfl⟩
    have hr := RootCoxeterLengthR14.rootReflection_conjugate
      P b C.coxeter C.rootWeyl C.simple_compat w a
    change w * C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a) * w⁻¹ =
      C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P (C.act w a)) at hr
    rw [hr]
    exact Subgroup.subset_closure ⟨C.act w a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
  · simpa using (subsystem C (C.imageSimple w J)).one_mem
  · intro u v _ _ hu hv
    have h := (subsystem C (C.imageSimple w J)).mul_mem hu hv
    simpa only [mul_assoc, inv_mul_cancel_left] using h
  · intro u _ hu
    have h := (subsystem C (C.imageSimple w J)).inv_mem hu
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h

theorem moved_subset (w : D.W) (J : Finset I) (hJ : J ⊆ b.support) :
    C.imageSimple w J ⊆ (movedBase C w b).support := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  exact Finset.mem_map.mpr ⟨i, hJ hi, rfl⟩

theorem reverser_conjugate (w : D.W) (J : Finset I) (hJ : J ⊆ b.support)
    (u v : D.W) (hu : u ∈ subsystem C J)
    (hv : v ∈ subsystem C (C.imageSimple w J))
    (huRev : ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act u a))
    (hvRev : ∀ a ∈ C.rootsIn (C.imageSimple w J),
      (movedBase C w b).IsPos a → ¬ (movedBase C w b).IsPos (C.act v a)) :
    v = w * u * w⁻¹ := by
  have hback : w⁻¹ * v * w ∈ subsystem C J := by
    have h := conjugate_mem C w⁻¹ (C.imageSimple w J) v hv
    simpa only [inv_inv, imageSimple_inv] using h
  have hbackRev : ∀ a ∈ C.rootsIn J,
      b.IsPos a → ¬ b.IsPos (C.act (w⁻¹ * v * w) a) := by
    intro a ha hp hpositive
    have hm := (rootsIn_act_iff C J w a).mpr ha
    have hn := hvRev (C.act w a) hm ((movedBase_isPos C w b a).mpr hp)
    apply hn
    have h := (movedBase_isPos C w b (C.act (w⁻¹ * v * w) a)).mpr hpositive
    simpa [RootCoordinates.act] using h
  have heq : w⁻¹ * v * w = u :=
    reverser_unique C J hJ _ _ hback hu hbackRev huRev
  have h := congrArg (fun z : D.W => w * z * w⁻¹) heq
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one] using h

theorem longest_conjugate (first : StandardLongestChoices C)
    (second : SubsystemLongestChoices C) (w : D.W) (J : Finset I)
    (hJ : J ⊆ b.support) :
    second.value (movedBase C w b) (C.imageSimple w J) =
      w * first.value J * w⁻¹ :=
  reverser_conjugate C w J hJ _ _ (first.in_subgroup J hJ)
    (second.in_subgroup _ _ (moved_subset C w J hJ)) (first.reverses J hJ)
    (second.reverses _ _ (moved_subset C w J hJ))

theorem wall_conjugate (first : StandardLongestChoices C)
    (second : SubsystemLongestChoices C) (w : D.W) (J : Finset I)
    (hJ : J ⊆ b.support) (a : I) (ha : a ∈ b.support) :
    wall C second (movedBase C w b) (C.imageSimple w J) (C.act w a) =
      w * standardWall C first J a * w⁻¹ := by
  have hi : insert (C.act w a) (C.imageSimple w J) =
      C.imageSimple w (insert a J) := by
    simp only [RootCoordinates.imageSimple, Finset.map_insert, Equiv.coe_toEmbedding]
  rw [wall, hi, longest_conjugate C first second w (insert a J)
    (Finset.insert_subset ha hJ), longest_conjugate C first second w J hJ]
  simp only [standardWall, mul_assoc, inv_mul_cancel_left]

end Feit.CarterLongestConjugationR15
