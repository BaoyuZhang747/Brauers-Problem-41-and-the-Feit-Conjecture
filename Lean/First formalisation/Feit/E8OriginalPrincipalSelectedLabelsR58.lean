import Feit.E8A4RestrictedPositiveSupportR58
import Feit.CarterRelativeActionR14

/-! Label the SAME principal Carter family through its actual restricted base.

The input T is the one already returned with its normalization tuple. Its
base equality is supplied by ReturnBase, not by a second selection. The
finite support equivalence is constructed from the actual root coordinates.
The action input is a square on the original roots, before T or ell appears;
the permutation of the selected generators is derived using their existing
linear independence and positive-ray action. The actual root/coroot/Borel
interpretation and residue-dependent positive normalizer remain explicit.
-/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.E8OriginalPrincipalSelectedLabelsR58
open CarterSplitRootCarrierR14 CarterRelativeActionR14
open E8A4RestrictedPositiveSupportR58

variable {G I X Y A Z : Type*} [Group G] [Fintype G] [Fintype I] [Fintype A]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Z] [Module ℚ Z]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (Q : RootPairing A ℚ X Z) [Q.IsCrystallographic] [Q.IsReduced]
  (beta : Q.Base) (coordinate : X →ₗ[ℚ] V)
  (hinj : Function.Injective coordinate)
  (hpositive : ∀ a, beta.IsPos a ↔ Positive (coordinate (Q.root a)))
  (hcoverage : ∀ x, Positive x → ∃ a, coordinate (Q.root a) = x)

private theorem empty_projection_injective :
    Function.Injective (C.rootSpan ∅).mkQ := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.ker_mkQ]
  simp only [RootCoordinates.rootSpan, Finset.coe_empty, Set.image_empty,
    Submodule.span_empty]

include hinj hpositive hcoverage in
/-- Transport the proved eight-root support to the GIVEN selected T. -/
theorem exists_selected_labels
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hbase : T = beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root)) :
    ∃ e : Label ≃ beta.support, ∃ ell : Label ≃ T,
      (∀ i, coordinate (Q.root (e i).val) = adjacent i) ∧
      (∀ i, (ell i : X ⧸ C.rootSpan ∅) =
        (C.rootSpan ∅).mkQ (Q.root (e i).val)) := by
  obtain ⟨e, he⟩ := exists_support_equiv beta coordinate hinj hpositive hcoverage
  let f : beta.support → T := fun a =>
    ⟨(C.rootSpan ∅).mkQ (Q.root a.val), by
      rw [hbase]
      exact Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a a' h
      apply Subtype.ext
      apply Q.root.injective
      exact empty_projection_injective C (congrArg Subtype.val h)
    · intro t
      have ht : t.val ∈ beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root) :=
        (congrArg (fun S : Finset (X ⧸ C.rootSpan ∅) => t.val ∈ S) hbase).mp t.property
      obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
      exact ⟨⟨a, ha⟩, Subtype.ext hat⟩
  let toT : beta.support ≃ T := Equiv.ofBijective f hf
  exact ⟨e, e.trans toT, he, fun _ => rfl⟩

include hinj hpositive hcoverage in
/-- The actual original root action determines the permutation of the SAME
selected family. sigma describes the root-coordinate action, so its choice
and the prime-residue orientation must come from the original normalizer. -/
theorem exists_selected_labels_with_action
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hbase : T = beta.support.image ((C.rootSpan ∅).mkQ ∘ Q.root))
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan ∅)))
    (u : D.W) (hu : C.imageSimple u ∅ = ∅)
    (sigma : Label → Label)
    (hactual : ∀ (a : A) (i : Label), coordinate (Q.root a) = adjacent i →
      coordinate ((C.rootWeyl u) • Q.root a) = adjacent (sigma i))
    (tau : Equiv.Perm T)
    (haction : ∀ q : T, ∃ c : ℚ, 0 < c ∧
      relativeEquiv C ∅ u hu q.val = c • (tau q : X ⧸ C.rootSpan ∅)) :
    ∃ e : Label ≃ beta.support, ∃ ell : Label ≃ T,
      (∀ i, coordinate (Q.root (e i).val) = adjacent i) ∧
      (∀ i, (ell i : X ⧸ C.rootSpan ∅) =
        (C.rootSpan ∅).mkQ (Q.root (e i).val)) ∧
      (∀ i, tau (ell i) = ell (sigma i)) := by
  obtain ⟨e, ell, he, hell⟩ :=
    exists_selected_labels C Q beta coordinate hinj hpositive hcoverage T hbase
  refine ⟨e, ell, he, hell, ?_⟩
  intro i
  obtain ⟨c, _, hc⟩ := haction (ell i)
  have hroot : (C.rootWeyl u) • Q.root (e i).val = Q.root (e (sigma i)).val := by
    apply hinj
    rw [hactual _ _ (he i), he (sigma i)]
  have hmove : relativeEquiv C ∅ u hu (ell i : X ⧸ C.rootSpan ∅) =
      (ell (sigma i) : X ⧸ C.rootSpan ∅) := by
    rw [hell, hell]
    change (C.rootSpan ∅).mkQ ((C.rootWeyl u) • Q.root (e i).val) =
      (C.rootSpan ∅).mkQ (Q.root (e (sigma i)).val)
    rw [hroot]
  exact (hlin.eq_of_smul_apply_eq_smul_apply 1 c
    (ell (sigma i)) (tau (ell i)) one_ne_zero
      (by simpa only [one_smul] using hmove.symm.trans hc)).symm

end Feit.E8OriginalPrincipalSelectedLabelsR58
