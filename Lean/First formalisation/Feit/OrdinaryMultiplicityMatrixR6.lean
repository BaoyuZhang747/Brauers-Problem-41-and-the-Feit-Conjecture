import Feit.FiniteInductionPairingR3
import Mathlib.GroupTheory.GroupAction.Basic

/-! Natural multiplicities for actual inflated ordinary induction, and the
finite invariant-matrix argument in marked_parabolic.tex 153--166. The entries
are genuine intertwiner dimensions. The matrix argument derives its matching
from transitivity and the total; it assumes no row sums or permutation. The
source-specific all-twist calculation and total reciprocity are separate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryMultiplicityMatrixR6

variable {N M : Type} [Group N] [Group M] [Finite N] [Finite M]

/-- Actual nonnegative integral multiplicity, including an inflation map. -/
def multiplicity (P : Subgroup N) (pi : P →* M) (chi : Irr N) (beta : Irr M) : ℕ :=
  Module.finrank ℂ (Representation.IntertwiningMap
    (beta.realization.representation.comp pi)
    (chi.realization.representation.comp P.subtype))

omit [Finite M] in
theorem multiplicity_cast (P : Subgroup N) (pi : P →* M)
    (chi : Irr N) (beta : Irr M) :
    (multiplicity P pi chi beta : ℂ) = characterInnerProduct
      (chi : N → ℂ) (inducedCharacterFunction P (fun p => beta (pi p))) := by
  let : Fintype N := Fintype.ofFinite N
  have h := FiniteInductionPairingR3.induced_representation P
    (beta.realization.representation.comp pi) chi.realization.representation
  rw [characterInnerProduct_comm] at h
  have hdim := characterInnerProduct_eq_finrank
    (beta.realization.representation.comp pi)
    (chi.realization.representation.comp P.subtype)
  change characterInnerProduct (beta.realization.character ∘ pi)
    (chi.realization.character ∘ P.subtype) = _ at hdim
  change characterInnerProduct chi.realization.character
    (inducedCharacterFunction P (beta.realization.character ∘ pi)) =
      characterInnerProduct (beta.realization.character ∘ pi)
        (chi.realization.character ∘ P.subtype) at h
  rw [Irr.realization_character, Irr.realization_character] at h hdim
  exact hdim.symm.trans h.symm

section FiniteMatrix
variable {I J A : Type*} [Fintype I] [Fintype J] [Group A]
  [MulAction A I] [MulAction A J]
  (m : I → J → ℕ)
  (hinv : ∀ (a : A) (i : I) (j : J), m (a • i) (a • j) = m i j)

include hinv

omit [Fintype I] in
theorem row_sum_smul (a : A) (i : I) :
    (∑ j, m (a • i) j) = ∑ j, m i j := by
  calc
    _ = ∑ j, m (a • i) (a • j) :=
      (Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm J) (m (a • i))).symm
    _ = _ := Finset.sum_congr rfl (fun j _ => hinv a i j)

theorem column_sum_smul (a : A) (j : J) :
    (∑ i, m i (a • j)) = ∑ i, m i j :=
  row_sum_smul (fun j i => m i j) (fun a j i => hinv a i j) a j

theorem row_sum_eq_one [MulAction.IsPretransitive A I]
    (htotal : (∑ i, ∑ j, m i j) = Fintype.card I) (i : I) :
    (∑ j, m i j) = 1 := by
  have hrow (i' : I) : (∑ j, m i' j) = ∑ j, m i j := by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A i i'
    exact row_sum_smul m hinv a i
  have he : Fintype.card I * (∑ j, m i j) = Fintype.card I * 1 := by
    simpa only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id, mul_one] using htotal
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  exact Nat.eq_of_mul_eq_mul_left hi he

theorem column_sum_eq_one [MulAction.IsPretransitive A J]
    (hcard : Fintype.card I = Fintype.card J)
    (htotal : (∑ i, ∑ j, m i j) = Fintype.card I) (j : J) :
    (∑ i, m i j) = 1 := by
  apply row_sum_eq_one (fun j i => m i j) (fun a j i => hinv a i j) _ j
  rw [Finset.sum_comm, htotal, hcard]

end FiniteMatrix

theorem unique_one_of_sum_eq_one {I : Type*} [Fintype I] (f : I → ℕ)
    (hsum : (∑ i, f i) = 1) : ∃! i, f i = 1 := by
  classical
  have hp : 0 < ∑ i, f i := by omega
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hp
  have hle : f i ≤ 1 := hsum ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (f j))
    (Finset.mem_univ i)
  have hf : f i = 1 := by omega
  refine ⟨i, hf, ?_⟩
  intro j hj
  by_contra hji
  have he := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  have hz : ∑ k ∈ Finset.univ.erase i, f k = 0 := by omega
  have hjle := Finset.single_le_sum (fun k _ => Nat.zero_le (f k))
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  omega

section Matching
variable {I J A : Type*} [Fintype I] [Fintype J] [Group A]
  [MulAction A I] [MulAction A J]
  [MulAction.IsPretransitive A I] [MulAction.IsPretransitive A J]
  (m : I → J → ℕ) (hinv : ∀ (a : A) (i : I) (j : J), m (a • i) (a • j) = m i j)
  (hcard : Fintype.card I = Fintype.card J)
  (htotal : (∑ i, ∑ j, m i j) = Fintype.card I)

include hinv htotal

omit [MulAction.IsPretransitive A J] in
theorem unique_in_each_row (i : I) : ∃! j, m i j = 1 :=
  unique_one_of_sum_eq_one (m i) (row_sum_eq_one m hinv htotal i)

include hcard in
omit [MulAction.IsPretransitive A I] in
theorem unique_in_each_column (j : J) : ∃! i, m i j = 1 :=
  unique_one_of_sum_eq_one (fun i => m i j) (column_sum_eq_one m hinv hcard htotal j)

/-- The bijection is constructed from the unique positive entry, not supplied. -/
def matching : I ≃ J :=
  Equiv.ofBijective (fun i => (unique_in_each_row m hinv htotal i).choose)
    ⟨by
      intro i i' he
      have hi := (unique_in_each_row m hinv htotal i).choose_spec.1
      have hi' := (unique_in_each_row m hinv htotal i').choose_spec.1
      dsimp only at he hi hi'
      rw [← he] at hi'
      exact (unique_in_each_column m hinv hcard htotal _).unique hi hi',
    by
      intro j
      obtain ⟨i, hi, _⟩ := unique_in_each_column m hinv hcard htotal j
      refine ⟨i, ?_⟩
      exact ((unique_in_each_row m hinv htotal i).choose_spec.2 j hi).symm⟩

theorem matching_entry (i : I) : m i (matching m hinv hcard htotal i) = 1 :=
  (unique_in_each_row m hinv htotal i).choose_spec.1

theorem entry_eq_indicator (i : I) (j : J) :
    m i j = if matching m hinv hcard htotal i = j then 1 else 0 := by
  classical
  by_cases he : matching m hinv hcard htotal i = j
  · rw [if_pos he, ← he]
    exact matching_entry m hinv hcard htotal i
  · rw [if_neg he]
    have hs := row_sum_eq_one m hinv htotal i
    have hjle : m i j ≤ 1 := hs ▸ Finset.single_le_sum (fun k _ => Nat.zero_le (m i k))
      (Finset.mem_univ j)
    have hjne : m i j ≠ 1 := by
      intro hj
      exact he ((unique_in_each_row m hinv htotal i).choose_spec.2 j hj).symm
    omega

end Matching
end Feit.OrdinaryMultiplicityMatrixR6
