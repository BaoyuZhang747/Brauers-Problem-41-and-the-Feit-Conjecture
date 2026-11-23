import Feit.E8SplitPrimeCuspidalTypesR48
import Mathlib.Data.Finset.Card

/-! The remaining finite part of split-prime Step 1. Raw component inclusion
places every irreducible centralizer root component inside a Levi component;
it supplies rank and root-count inequalities, not the desired Levi type.
Equality of total semisimple ranks and the proper rank bound force both
component lists to be empty or the same single D4, E6 or E7 component.
Actual root-set inclusion plus these equal cardinalities gives root-set
identity. Translating this identity to the SAME reductive subgroups/central
parameter remains the original root-datum dictionary, not a new axiom.
-/
set_option Elab.async false
namespace Feit.E8SplitPrimeProperSupportR48
open E8SplitPrimeCuspidalTypesR48 E8SplitPrimeCuspidalTypesR48.Component

private theorem rank_append (xs ys : List Component) :
    semisimpleRank (xs ++ ys) = semisimpleRank xs + semisimpleRank ys := by
  induction xs with
  | nil => simp [semisimpleRank]
  | cons c cs ih => simp [semisimpleRank, ih, Nat.add_assoc]

private theorem rank_zero_iff (xs : List Component) :
    semisimpleRank xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [semisimpleRank]
  | cons c cs => cases c <;> simp [semisimpleRank, componentRank]

private theorem singleton_of_mem_rank_le (xs : List Component) (a : Component)
    (ha : a ∈ xs) (hr : semisimpleRank xs ≤ componentRank a) : xs = [a] := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp ha
  rw [rank_append] at hr
  simp only [semisimpleRank] at hr
  have hb : semisimpleRank before = 0 := by omega
  have ha' : semisimpleRank after = 0 := by omega
  rw [rank_zero_iff] at hb ha'
  simp [hb, ha']

/-- The sole centralizer component fills the SAME original Levi component. -/
theorem singleton_cuspidal_support (c : Component) (levi : List Component)
    (hc : CuspidalComponent c) (hproper : semisimpleRank levi < 8)
    (hrank : componentRank c = semisimpleRank levi)
    (hembed : ∃ a ∈ levi, componentRank c ≤ componentRank a ∧
      rootCount c ≤ rootCount a) : levi = [c] := by
  obtain ⟨a, ha, hle, hroots⟩ := hembed
  have hsingle : levi = [a] := singleton_of_mem_rank_le levi a ha (by omega)
  have heq : componentRank c = componentRank a := by
    simpa only [hsingle, semisimpleRank, Nat.add_zero] using hrank
  have hp : componentRank c < 8 := by omega
  have hac := equal_rank_ambient_component c a hc hp heq hroots
  simpa only [hac] using hsingle

/-- The proper support is toral, D4, E6 or E7, with identical component lists
for the SAME centralizer and Levi. No such support classification is assumed. -/
theorem original_proper_support_components (centralizer levi : List Component)
    (hcuspidal : ∀ c ∈ centralizer, CuspidalComponent c)
    (hrank : semisimpleRank centralizer = semisimpleRank levi)
    (hproper : semisimpleRank levi < 8)
    (hembed : ∀ c ∈ centralizer, ∃ a ∈ levi,
      componentRank c ≤ componentRank a ∧ rootCount c ≤ rootCount a) :
    (centralizer = [] ∧ levi = []) ∨
      (centralizer = [d4] ∧ levi = [d4]) ∨
      (centralizer = [e6] ∧ levi = [e6]) ∨
      (centralizer = [e7] ∧ levi = [e7]) := by
  have hlt : semisimpleRank centralizer < 8 := by omega
  rcases proper_cuspidal_components centralizer hcuspidal hlt with hz | hd | he6 | he7
  · left
    refine ⟨hz, ?_⟩
    apply (rank_zero_iff levi).mp
    simpa only [hz, semisimpleRank] using hrank.symm
  · right; left
    refine ⟨hd, ?_⟩
    apply singleton_cuspidal_support d4 levi (by trivial) hproper
    · simpa only [hd, semisimpleRank, Nat.add_zero] using hrank
    · exact hembed d4 (by simp [hd])
  · right; right; left
    refine ⟨he6, ?_⟩
    apply singleton_cuspidal_support e6 levi (by trivial) hproper
    · simpa only [he6, semisimpleRank, Nat.add_zero] using hrank
    · exact hembed e6 (by simp [he6])
  · right; right; right
    refine ⟨he7, ?_⟩
    apply singleton_cuspidal_support e7 levi (by trivial) hproper
    · simpa only [he7, semisimpleRank, Nat.add_zero] using hrank
    · exact hembed e7 (by simp [he7])

/-- Apply only to the actual common-root-space inclusion and the cardinalities
of the same identified root type, never to unrelated counted copies. -/
theorem original_root_sets_equal {R : Type*} [DecidableEq R]
    (centralizerRoots leviRoots : Finset R) (c : Component)
    (hsub : centralizerRoots ⊆ leviRoots)
    (hc : centralizerRoots.card = rootCount c)
    (hl : leviRoots.card = rootCount c) : centralizerRoots = leviRoots := by
  apply Finset.eq_of_subset_of_card_le hsub
  omega

#check singleton_cuspidal_support
#check original_proper_support_components
#check original_root_sets_equal
end Feit.E8SplitPrimeProperSupportR48
