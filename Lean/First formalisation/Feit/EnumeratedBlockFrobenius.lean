import Feit.EnumeratedBlockAllocations

/-! The source permutation preserves the enumerations while moving blocks. -/
noncomputable section
namespace Feit.EnumeratedBlockAllocations
open scoped Pointwise BigOperators

variable {J : Type*} (n : J → ℕ) (s : Equiv.Perm J)
  (hn : ∀ j, n (s j) = n j)

/-- The same ordinal entry in the permuted block. -/
def blockEquiv (j : J) : Fin (n j) ≃ Fin (n (s j)) := finCongr (hn j).symm

@[simp] theorem blockEquiv_val (j : J) (x : Fin (n j)) :
    (blockEquiv n s hn j x).val = x.val := rfl

/-- Literal permutation of subsets induced by the enumerated-block permutation. -/
def frobenius : Subsets n ≃ Subsets n :=
  Equiv.piCongr s (fun j => (blockEquiv n s hn j).finsetCongr)

@[simp] theorem frobenius_apply (T : Subsets n) (j : J) :
    frobenius n s hn T (s j) = (T j).map (blockEquiv n s hn j).toEmbedding :=
  Equiv.piCongr_apply_apply _ _ _ _

/-- Conjugation of the product of symmetric groups by the actual block permutation. -/
def frobeniusAut : MulAut (Weyl n) where
  toEquiv := Equiv.piCongr (Z := fun j => Equiv.Perm (Fin (n j))) s (fun j => (blockEquiv n s hn j).permCongr)
  map_mul' v w := by
    funext j
    obtain ⟨i, rfl⟩ := s.surjective j
    change (Equiv.piCongr (Z := fun j => Equiv.Perm (Fin (n j))) s (fun j => (blockEquiv n s hn j).permCongr)) (v * w) (s i) =
      (Equiv.piCongr (Z := fun j => Equiv.Perm (Fin (n j))) s (fun j => (blockEquiv n s hn j).permCongr)) v (s i) *
      (Equiv.piCongr (Z := fun j => Equiv.Perm (Fin (n j))) s (fun j => (blockEquiv n s hn j).permCongr)) w (s i)
    simp only [Equiv.piCongr_apply_apply, Pi.mul_apply]
    exact (blockEquiv n s hn i).permCongrHom.map_mul (v i) (w i)

@[simp] theorem frobeniusAut_apply (w : Weyl n) (j : J) :
    frobeniusAut n s hn w (s j) = (blockEquiv n s hn j).permCongr (w j) :=
  Equiv.piCongr_apply_apply _ _ _ _

lemma finsetCongr_smul {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (w : Equiv.Perm X) (T : Finset X) :
    e.finsetCongr (w • T) = e.permCongr w • e.finsetCongr T := by
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  simp only [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    Finset.mem_smul_finset, Equiv.Perm.smul_def, Equiv.permCongr_apply, e.injective.eq_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e y, by simpa using hy, by simpa using hxy⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨e.symm y, hy, hxy⟩

theorem frobenius_smul (w : Weyl n) (T : Subsets n) :
    frobenius n s hn (w • T) = frobeniusAut n s hn w • frobenius n s hn T := by
  funext j
  obtain ⟨i, rfl⟩ := s.surjective j
  change frobenius n s hn (w • T) (s i) =
    frobeniusAut n s hn w (s i) • frobenius n s hn T (s i)
  simp only [frobenius_apply, frobeniusAut_apply]
  exact finsetCongr_smul (blockEquiv n s hn i) (w i) (T i)

@[simp] theorem allocation_frobenius (T : Subsets n) (j : J) :
    (allocation n (frobenius n s hn T) (s j)).val = (allocation n T j).val := by
  change (frobenius n s hn T (s j)).card = (T j).card
  rw [frobenius_apply, Finset.card_map]

def FixedAllocation (e : Allocations n) : Prop := ∀ j, (e (s j)).val = (e j).val

/-- A twisted fixed subset necessarily has a fixed allocation vector. -/
theorem allocation_fixed_of_incidence (w : Weyl n) (T : Subsets n)
    (h : w • frobenius n s hn T = T) : FixedAllocation n s (allocation n T) := by
  have ha := congrArg (allocation n) h
  rw [allocation_smul] at ha
  intro j
  calc
    _ = (allocation n (frobenius n s hn T) (s j)).val :=
      congrArg (fun e : Allocations n => (e (s j)).val) ha.symm
    _ = _ := allocation_frobenius n s hn T j

/-- Initial-entry representatives are fixed exactly when their allocation is. -/
theorem frobenius_representative (e : Allocations n) (he : FixedAllocation n s e) :
    frobenius n s hn (representative n e) = representative n e := by
  funext j
  obtain ⟨i, rfl⟩ := s.surjective j
  rw [frobenius_apply]
  ext x
  obtain ⟨y, rfl⟩ := (blockEquiv n s hn i).surjective x
  simp only [representative, Finset.mem_map_equiv, mem_initialBlock, blockEquiv_val, Equiv.symm_apply_apply]
  rw [he i]

variable [Fintype J] [DecidableEq J]

/-- Actual cardinality of a subset of the disjoint union of the blocks. -/
def size (T : Subsets n) : ℕ := ∑ j, (T j).card

omit [DecidableEq J] in
@[simp] theorem size_smul (w : Weyl n) (T : Subsets n) : size n (w • T) = size n T := by
  unfold size
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.card_smul_finset (w j) (T j)

omit [DecidableEq J] in
@[simp] theorem size_frobenius (T : Subsets n) :
    size n (frobenius n s hn T) = size n T := by
  unfold size
  rw [← Equiv.sum_comp s (fun j => (frobenius n s hn T j).card)]
  simp only [frobenius_apply, Finset.card_map]

omit [Fintype J] [DecidableEq J] in
/-- Incidence is empty away from the fixed allocation vectors. -/
theorem fiber_isEmpty_of_not_fixed (T : Subsets n)
    (h : ¬ FixedAllocation n s (allocation n T)) :
    IsEmpty (TwistedAllocationAverage.Fiber (W := Weyl n) (frobenius n s hn) T) :=
  ⟨fun w => h (allocation_fixed_of_incidence n s hn w.val T w.property)⟩

end Feit.EnumeratedBlockAllocations
