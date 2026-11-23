import Feit.CenteredStringHermitianR2

/-! Canonical reversal pairs and middle coordinates of the actual centered
string index. The explicit coordinate equivalence has two-element blocks
and singleton blocks, ready for literal block-diagonal matrix assembly. -/

noncomputable section
namespace Feit.CenteredReversalBlocksR3
open CenteredJordanSumR2 CenteredStringHermitianR2

variable {S : Type*} (lengths : S → ℕ)

abbrev Pairs := {i : Index lengths // i.2.val < (reversal lengths i).2.val}
abbrev Fixed := {i : Index lengths // i = reversal lengths i}
abbrev Blocks := Pairs lengths ⊕ Fixed lengths

abbrev blockSize : Blocks lengths → ℕ
  | .inl _ => 2
  | .inr _ => 1

@[simp] theorem blockSize_pair (i : Pairs lengths) : blockSize lengths (.inl i) = 2 := rfl
@[simp] theorem blockSize_fixed (i : Fixed lengths) : blockSize lengths (.inr i) = 1 := rfl

@[simp] theorem reversal_twice (i : Index lengths) :
    reversal lengths (reversal lengths i) = i := reversal_involutive lengths i

theorem eq_reversal_iff_val_eq (i : Index lengths) :
    i = reversal lengths i ↔ i.2.val = (reversal lengths i).2.val := by
  constructor
  · exact congrArg (fun j : Index lengths => j.2.val)
  · rcases i with ⟨s, i⟩
    intro h
    exact congrArg (fun j : Fin (lengths s) => (⟨s, j⟩ : Index lengths)) (Fin.ext h)

def orbitMap : (Σ b : Blocks lengths, Fin (blockSize lengths b)) → Index lengths
  | ⟨.inl i, j⟩ => if j.val = 0 then i.val else reversal lengths i.val
  | ⟨.inr i, _⟩ => i.val

def orbitInv (i : Index lengths) : Σ b : Blocks lengths, Fin (blockSize lengths b) :=
  if h : i.2.val < (reversal lengths i).2.val then
    ⟨.inl ⟨i, h⟩, 0⟩
  else if h' : (reversal lengths i).2.val < i.2.val then
    ⟨.inl ⟨reversal lengths i, by
      rcases i with ⟨s, i⟩
      simpa only [reversal_apply, Fin.rev_rev] using h'⟩, 1⟩
  else
    ⟨.inr ⟨i, (eq_reversal_iff_val_eq lengths i).mpr (by omega)⟩, 0⟩

theorem orbitMap_orbitInv (i : Index lengths) : orbitMap lengths (orbitInv lengths i) = i := by
  rcases i with ⟨s, i⟩
  by_cases h : i.val < i.rev.val
  · unfold orbitInv
    erw [dif_pos h]
    rfl
  · by_cases h' : i.rev.val < i.val
    · unfold orbitInv
      erw [dif_neg h, dif_pos h']
      exact reversal_twice lengths ⟨s, i⟩
    · unfold orbitInv
      erw [dif_neg h, dif_neg h']
      rfl

theorem orbitInv_orbitMap (z : Σ b : Blocks lengths, Fin (blockSize lengths b)) :
    orbitInv lengths (orbitMap lengths z) = z := by
  rcases z with ⟨i | i, j⟩
  · rcases i with ⟨⟨s, i⟩, hi⟩
    change i.val < i.rev.val at hi
    fin_cases j
    · change orbitInv lengths ⟨s, i⟩ = ⟨.inl ⟨⟨s, i⟩, hi⟩, 0⟩
      unfold orbitInv
      erw [dif_pos hi]
    · have hnot : ¬ i.rev.val < i.val := Nat.not_lt.mpr (Nat.le_of_lt hi)
      have hnot' : ¬ i.rev.val < i.rev.rev.val := by rw [Fin.rev_rev]; exact hnot
      have hi' : i.rev.rev.val < i.rev.val := by rw [Fin.rev_rev]; exact hi
      change orbitInv lengths ⟨s, i.rev⟩ = ⟨.inl ⟨⟨s, i⟩, hi⟩, 1⟩
      unfold orbitInv
      erw [dif_neg hnot', dif_pos hi']
      simp only [reversal_apply]
      apply Sigma.ext
      · apply congrArg Sum.inl
        apply Subtype.ext
        exact congrArg (fun j : Fin (lengths s) => (⟨s, j⟩ : Index lengths)) (Fin.rev_rev i)
      · rfl
  · rcases i with ⟨⟨s, i⟩, hi⟩
    have hval := (eq_reversal_iff_val_eq lengths ⟨s, i⟩).mp hi
    change i.val = i.rev.val at hval
    fin_cases j
    change orbitInv lengths ⟨s, i⟩ = ⟨.inr ⟨⟨s, i⟩, hi⟩, 0⟩
    unfold orbitInv
    erw [dif_neg (by omega : ¬ i.val < i.rev.val),
      dif_neg (by omega : ¬ i.rev.val < i.val)]

/-- Actual coordinates indexed by reversal pairs and middle singleton blocks. -/
def orbitEquiv : (Σ b : Blocks lengths, Fin (blockSize lengths b)) ≃ Index lengths where
  toFun := orbitMap lengths
  invFun := orbitInv lengths
  left_inv := orbitInv_orbitMap lengths
  right_inv := orbitMap_orbitInv lengths

@[simp] theorem orbitEquiv_pair_zero (i : Pairs lengths) :
    orbitEquiv lengths ⟨.inl i, 0⟩ = i.val := rfl

@[simp] theorem orbitEquiv_pair_one (i : Pairs lengths) :
    orbitEquiv lengths ⟨.inl i, 1⟩ = reversal lengths i.val := rfl

@[simp] theorem orbitEquiv_fixed (i : Fixed lengths) (j : Fin 1) :
    orbitEquiv lengths ⟨.inr i, j⟩ = i.val := rfl

/-- Reversal in local block coordinates swaps a pair and fixes a singleton. -/
def blockReversal : (b : Blocks lengths) → Equiv.Perm (Fin (blockSize lengths b))
  | .inl _ => Fin.revPerm
  | .inr _ => Equiv.refl _

theorem orbitEquiv_blockReversal (b : Blocks lengths) (j : Fin (blockSize lengths b)) :
    orbitEquiv lengths ⟨b, blockReversal lengths b j⟩ =
      reversal lengths (orbitEquiv lengths ⟨b, j⟩) := by
  rcases b with i | i
  · fin_cases j
    · rfl
    · exact (reversal_twice lengths i.val).symm
  · exact i.property

theorem reversal_ne_of_block_ne (b c : Blocks lengths) (hbc : b ≠ c)
    (i : Fin (blockSize lengths b)) (j : Fin (blockSize lengths c)) :
    reversal lengths (orbitEquiv lengths ⟨b, i⟩) ≠ orbitEquiv lengths ⟨c, j⟩ := by
  rw [← orbitEquiv_blockReversal]
  intro h
  exact hbc (congrArg Sigma.fst ((orbitEquiv lengths).injective h))

theorem reversal_eq_iff_same_block_coordinate (b : Blocks lengths)
    (i j : Fin (blockSize lengths b)) :
    reversal lengths (orbitEquiv lengths ⟨b, i⟩) = orbitEquiv lengths ⟨b, j⟩ ↔
      blockReversal lengths b i = j := by
  rw [← orbitEquiv_blockReversal]
  constructor
  · intro h
    exact Fin.ext (congrArg (fun z : Σ b : Blocks lengths, Fin (blockSize lengths b) => z.2.val)
      ((orbitEquiv lengths).injective h))
  · intro h
    rw [h]

end Feit.CenteredReversalBlocksR3
