import Feit.CenteredJordanSumR2
import Mathlib.Data.Fin.Tuple.Sort

/-! Sort the actual centered Jordan-string weights, retaining every repeated
weight. An explicit permutation gives a dominant ordering; every adjacent
weight difference is 0, 1, or 2. The proof is integer combinatorics and makes
no assumption on a coefficient field or the positivity of every string length.
It does not assert an algebraic-group classification or a character formula. -/

noncomputable section
namespace Feit.CenteredWeightRootLabelsR3
open CenteredJordanSumR2

variable {S : Type*} (lengths : S → ℕ)

/-- Any gap exceeding two between actual weights contains another actual
weight. Step within one of the two strings, including when one endpoint is
already at the bottom of its string. -/
theorem exists_weight_between (a b : Index lengths)
    (hgap : weights lengths a + 2 < weights lengths b) :
    ∃ c : Index lengths, weights lengths a < weights lengths c ∧
      weights lengths c < weights lengths b := by
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  by_cases hj : j.val + 1 < lengths t
  · refine ⟨⟨t, ⟨j.val + 1, hj⟩⟩, ?_, ?_⟩ <;>
      dsimp [weights, CenteredJordanStringsR2.weight] at * <;> omega
  · have hi : 0 < i.val := by
      have hi' := i.isLt
      have hj' := j.isLt
      dsimp [weights, CenteredJordanStringsR2.weight] at hgap
      omega
    refine ⟨⟨s, ⟨i.val - 1, by omega⟩⟩, ?_, ?_⟩ <;>
      dsimp [weights, CenteredJordanStringsR2.weight] at * <;> omega

/-- This bound applies to any actual dominant enumeration, rather than
depending on how ties in a particular sorting algorithm are resolved. -/
theorem adjacent_gap_le_two {m : ℕ} (e : Fin m ≃ Index lengths)
    (he : Antitone (fun i => weights lengths (e i)))
    (i j : Fin m) (hij : i.val + 1 = j.val) :
    weights lengths (e i) - weights lengths (e j) ≤ 2 := by
  by_contra! hgap
  obtain ⟨c,hjc,hci⟩ := exists_weight_between lengths (e j) (e i) (by omega)
  let k := e.symm c
  have hk : e k = c := e.apply_symm_apply c
  have hik : i < k := by
    by_contra! hki
    have h := he hki
    dsimp only at h
    rw [hk] at h
    omega
  have hkj : k < j := by
    by_contra! hjk
    have h := he hjk
    dsimp only at h
    rw [hk] at h
    omega
  have hik' : i.val < k.val := hik
  have hkj' : k.val < j.val := hkj
  omega

theorem adjacent_gap_cases {m : ℕ} (e : Fin m ≃ Index lengths)
    (he : Antitone (fun i => weights lengths (e i)))
    (i j : Fin m) (hij : i.val + 1 = j.val) :
    weights lengths (e i) - weights lengths (e j) = 0 ∨
      weights lengths (e i) - weights lengths (e j) = 1 ∨
      weights lengths (e i) - weights lengths (e j) = 2 := by
  have hupper := adjacent_gap_le_two lengths e he i j hij
  have hlower := he (show i ≤ j from by change i.val ≤ j.val; omega)
  dsimp only at hlower
  omega

variable [Fintype S]

/-- The underlying unsorted enumeration is an actual bijection with all
string positions. Strings of length zero contribute no positions. -/
def enumeration : Fin (Fintype.card (Index lengths)) ≃ Index lengths :=
  (Fintype.equivFin (Index lengths)).symm

/-- Sorting in the order dual arranges the original weights in decreasing
order; the sorting permutation retains multiplicities. -/
def sortingPermutation : Equiv.Perm (Fin (Fintype.card (Index lengths))) :=
  Tuple.sort (fun i => OrderDual.toDual (weights lengths (enumeration lengths i)))

def dominantIndex : Fin (Fintype.card (Index lengths)) ≃ Index lengths :=
  (sortingPermutation lengths).trans (enumeration lengths)

def dominantWeights (i : Fin (Fintype.card (Index lengths))) : ℤ :=
  weights lengths (dominantIndex lengths i)

theorem dominantWeights_antitone : Antitone (dominantWeights lengths) :=
  Tuple.monotone_sort (fun i => OrderDual.toDual (weights lengths (enumeration lengths i)))

theorem dominantWeights_perm :
    (List.ofFn (dominantWeights lengths)).Perm
      (List.ofFn (fun i => weights lengths (enumeration lengths i))) := by
  exact (sortingPermutation lengths).ofFn_comp_perm
    (fun i => weights lengths (enumeration lengths i))

/-- The literal adjacent differences in the dominant tuple, indexed by
the usual simple-root positions. The empty and one-dimensional cases have
no such positions. -/
def simpleRootLabel (i : Fin (Fintype.card (Index lengths) - 1)) : ℤ :=
  dominantWeights lengths ⟨i.val, by have h := i.isLt; omega⟩ -
    dominantWeights lengths ⟨i.val + 1, by have h := i.isLt; omega⟩

theorem simpleRootLabel_cases (i : Fin (Fintype.card (Index lengths) - 1)) :
    simpleRootLabel lengths i = 0 ∨ simpleRootLabel lengths i = 1 ∨
      simpleRootLabel lengths i = 2 :=
  adjacent_gap_cases lengths (dominantIndex lengths) (dominantWeights_antitone lengths)
    ⟨i.val, by have h := i.isLt; omega⟩
    ⟨i.val + 1, by have h := i.isLt; omega⟩ rfl

theorem simpleRootLabel_nonneg (i : Fin (Fintype.card (Index lengths) - 1)) :
    0 ≤ simpleRootLabel lengths i := by
  rcases simpleRootLabel_cases lengths i with h | h | h <;> omega

theorem simpleRootLabel_le_two (i : Fin (Fintype.card (Index lengths) - 1)) :
    simpleRootLabel lengths i ≤ 2 := by
  rcases simpleRootLabel_cases lengths i with h | h | h <;> omega

end Feit.CenteredWeightRootLabelsR3
