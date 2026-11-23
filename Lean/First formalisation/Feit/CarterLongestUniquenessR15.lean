import Feit.CarterRelativeWallSignR15
import Feit.CarterGalleryRootCertificatesR14

/-! Uniqueness and inversion of the actual subsystem-longest choices.
Positivity preservation implies identity by a genuine Coxeter descent. Two
subsystem reversers then agree using actual root negation and subgroup closure,
without a supplied longest uniqueness or involution premise. -/
noncomputable section
open scoped Classical
namespace Feit.CarterLongestUniquenessR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open RootCoxeterLengthR14 CarterGalleryRootCertificatesR14 CarterRelativeWallSignR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem eq_one_of_preserves_positive (w : D.W)
    (hw : ∀ a : I, b.IsPos a → b.IsPos (C.act w a)) : w = 1 := by
  by_contra hn
  obtain ⟨i, hi⟩ := C.coxeter.exists_rightDescent_of_ne_one hn
  have hneg : ¬ b.IsPos (C.act w i) := by
    apply (negative_iff_length_mul_reflection_lt P b C.coxeter C.rootWeyl
      C.simple_compat w i (b.isPos_of_mem_support i.property)).mpr
    rw [rootReflection_simple P b C.coxeter C.rootWeyl C.simple_compat]
    exact hi
  exact hneg (hw i (b.isPos_of_mem_support i.property))

theorem eq_one_of_preserves_subsystem (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ Subgroup.closure {v | ∃ i ∈ J,
      v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)})
    (hpos : ∀ a ∈ C.rootsIn J, b.IsPos a → b.IsPos (C.act w a)) : w = 1 := by
  apply eq_one_of_preserves_positive C w
  intro a ha
  by_cases hmem : a ∈ C.rootsIn J
  · exact hpos a hmem ha
  · exact ((closure_preserves C J hJ w hw).2 a hmem).mpr ha

theorem inverse_reverses (J : Finset I) (hJ : J ⊆ b.support)
    (w : D.W) (hw : w ∈ Subgroup.closure {v | ∃ i ∈ J,
      v = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)})
    (hrev : ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act w a)) :
    ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act w⁻¹ a) := by
  intro a ha hp hback
  have hmem : C.act w⁻¹ a ∈ C.rootsIn J :=
    ((closure_preserves C J hJ w⁻¹ (Subgroup.inv_mem _ hw)).1
      J (fun _ h => h) a).mpr ha
  have hn := hrev _ hmem hback
  apply hn
  simpa [RootCoordinates.act] using hp

theorem reverser_unique (J : Finset I) (hJ : J ⊆ b.support)
    (u v : D.W)
    (hu : u ∈ Subgroup.closure {w | ∃ i ∈ J,
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)})
    (hv : v ∈ Subgroup.closure {w | ∃ i ∈ J,
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P i)})
    (huRev : ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act u a))
    (hvRev : ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act v a)) : u = v := by
  apply mul_inv_eq_one.mp
  apply eq_one_of_preserves_subsystem C J hJ (u * v⁻¹)
    (Subgroup.mul_mem _ hu (Subgroup.inv_mem _ hv))
  intro a ha hp
  let beta : I := C.act v⁻¹ a
  have hbeta : beta ∈ C.rootsIn J :=
    ((closure_preserves C J hJ v⁻¹ (Subgroup.inv_mem _ hv)).1
      J (fun _ h => h) a).mpr ha
  have hn : ¬ b.IsPos beta := inverse_reverses C J hJ v hv hvRev a ha hp
  have hnegmem : P.reflectionPerm beta beta ∈ C.rootsIn J := by
    change P.root (P.reflectionPerm beta beta) ∈ C.rootSpan J
    rw [P.root_reflectionPerm, P.reflection_apply_self]
    exact (C.rootSpan J).neg_mem hbeta
  have hnegpos := (reflected_self_pos_iff P b beta).mpr hn
  have hnot := huRev _ hnegmem hnegpos
  change ¬ b.IsPos (rootAction P C.rootWeyl u (P.reflectionPerm beta beta)) at hnot
  rw [rootAction_reflected_self] at hnot
  have hpositive : b.IsPos (rootAction P C.rootWeyl u beta) := by
    by_contra h
    exact hnot ((reflected_self_pos_iff P b _).mpr h)
  simpa only [beta, rootAction, RootCoordinates.act, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    map_mul, Equiv.Perm.mul_apply] using hpositive

theorem longest_choices_equal (first second : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) : first.value J = second.value J :=
  reverser_unique C J hJ _ _ (first.in_subgroup J hJ) (second.in_subgroup J hJ)
    (first.reverses J hJ) (second.reverses J hJ)

theorem longest_inv (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) : (longest.value J)⁻¹ = longest.value J :=
  reverser_unique C J hJ _ _ (Subgroup.inv_mem _ (longest.in_subgroup J hJ))
    (longest.in_subgroup J hJ)
    (inverse_reverses C J hJ _ (longest.in_subgroup J hJ) (longest.reverses J hJ))
    (longest.reverses J hJ)

theorem longest_square (longest : StandardLongestChoices C)
    (J : Finset I) (hJ : J ⊆ b.support) : longest.value J ^ 2 = 1 := by
  rw [pow_two]
  calc
    _ = longest.value J * (longest.value J)⁻¹ := by rw [longest_inv C longest J hJ]
    _ = 1 := mul_inv_cancel _

end Feit.CarterLongestUniquenessR15
