import Feit.E8SplitPrimeProperSupportR48
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Center

/-! Original E8 split-prime Step 1: attach the passed finite root-type
deduction to the SAME algebraic-point centralizer and Levi. Both groups use
the SAME ambient torus and root-group dictionary. GM 2.2.13 supplies the
connected centralizer generators; connectedness is separately required in
its original source application. Applying the SAME GM 2.2.13 inside the
Levi at the identity supplies its torus and all root-group generators.
No finite-fixed-point group is identified with an algebraic-point group,
and no centralizer equality or central-parameter conclusion is an input.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalCentralizerSupportR49
open E8SplitPrimeCuspidalTypesR48 E8SplitPrimeCuspidalTypesR48.Component

variable {G R : Type*} [Group G] [DecidableEq R]

/-- The original shared torus and root-subgroup generation formula. -/
def rootGenerated (torus : Subgroup G) (roots : Finset R)
    (rootGroup : R → Subgroup G) : Subgroup G :=
  torus ⊔ ⨆ r ∈ roots, rootGroup r

/-- A connected centralizer and its original proper Levi have equal actual
root sets, hence equal actual point groups, and the original parameter is
central in that Levi. The type classification is derived by the passed
finite proof, not supplied as an outcome. -/
theorem original_support_is_central
    (C M torus : Subgroup G) (t : M)
    (centralizerRoots leviRoots : Finset R) (rootGroup : R → Subgroup G)
    (centralizerTypes leviTypes : List Component)
    (hcuspidal : ∀ c ∈ centralizerTypes, CuspidalComponent c)
    (hrank : semisimpleRank centralizerTypes = semisimpleRank leviTypes)
    (hproper : semisimpleRank leviTypes < 8)
    (hembed : ∀ c ∈ centralizerTypes, ∃ a ∈ leviTypes,
      componentRank c ≤ componentRank a ∧ rootCount c ≤ rootCount a)
    (hsub : centralizerRoots ⊆ leviRoots)
    (hcentralizerCount : centralizerRoots.card = (centralizerTypes.map rootCount).sum)
    (hleviCount : leviRoots.card = (leviTypes.map rootCount).sum)
    (hcentralizerGenerated : C = rootGenerated torus centralizerRoots rootGroup)
    (hleviGenerated : M = rootGenerated torus leviRoots rootGroup)
    (hcentralizer : C = M ⊓ Subgroup.centralizer ({(t : G)} : Set G)) :
    ((centralizerTypes = [] ∧ leviTypes = []) ∨
      (centralizerTypes = [d4] ∧ leviTypes = [d4]) ∨
      (centralizerTypes = [e6] ∧ leviTypes = [e6]) ∨
      (centralizerTypes = [e7] ∧ leviTypes = [e7])) ∧
      centralizerRoots = leviRoots ∧ C = M ∧ t ∈ Subgroup.center M := by
  have htypes := E8SplitPrimeProperSupportR48.original_proper_support_components
    centralizerTypes leviTypes hcuspidal hrank hproper hembed
  have hcomponents : centralizerTypes = leviTypes := by
    rcases htypes with h | h | h | h
    all_goals exact h.1.trans h.2.symm
  have hcard : centralizerRoots.card = leviRoots.card := by
    rw [hcentralizerCount, hleviCount, hcomponents]
  have hroots : centralizerRoots = leviRoots :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hCM : C = M := by
    rw [hcentralizerGenerated, hleviGenerated, hroots]
  refine ⟨htypes, hroots, hCM, ?_⟩
  apply Subgroup.mem_center_iff.mpr
  intro m
  apply Subtype.ext
  have hm : (m : G) ∈ C := by rw [hCM]; exact m.property
  rw [hcentralizer] at hm
  exact ((Subgroup.mem_centralizer_iff.mp hm.2) (t : G) (by simp)).symm

#check rootGenerated
#check original_support_is_central
end Feit.E8OriginalCentralizerSupportR49
