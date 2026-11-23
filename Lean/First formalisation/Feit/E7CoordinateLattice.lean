import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Explicit integral coordinates for the A7 inclusion in the usual E7
hyperplane lattice, scaled by two. The larger lattice has sum zero and all
coordinates of the same parity. This file proves the index, not an algebraic
group model or a root-datum-to-isogeny theorem. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

abbrev Vector := Fin 8 → ℤ

def a7 : AddSubgroup Vector where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ i, v i = 0 at hv
    change ∑ i, w i = 0 at hw
    simp [Finset.sum_add_distrib, hv, hw]
  neg_mem' := by
    intro v hv
    change ∑ i, v i = 0 at hv
    simp [Finset.sum_neg_distrib, hv]

def e7 : AddSubgroup Vector where
  carrier := {v | (∑ i, v i = 0) ∧ ∀ i, (v i : ZMod 2) = (v 0 : ZMod 2)}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, pv⟩ ⟨hw, pw⟩
    exact ⟨by simp [Finset.sum_add_distrib, hv, hw], by intro i; simpa using congrArg₂ (· + ·) (pv i) (pw i)⟩
  neg_mem' := by
    rintro v ⟨hv, pv⟩
    exact ⟨by simp [Finset.sum_neg_distrib, hv], by intro i; simpa using congrArg Neg.neg (pv i)⟩

def inclusion : a7 →+ e7 where
  toFun v := ⟨fun i => 2 * v.1 i, by
    refine ⟨?_, ?_⟩
    · rw [← Finset.mul_sum, v.2, mul_zero]
    · intro i
      simp only [Int.cast_mul]
      change (2 : ZMod 2) * (v.1 i : ZMod 2) = 2 * (v.1 0 : ZMod 2)
      rw [show (2 : ZMod 2) = 0 by decide]
      simp⟩
  map_zero' := by ext i; simp
  map_add' v w := by
    ext i
    change 2 * (v.1 i + w.1 i) = 2 * v.1 i + 2 * w.1 i
    ring

theorem inclusion_injective : Function.Injective inclusion := by
  intro v w h
  apply Subtype.ext
  funext i
  have hi := congrArg (fun z : e7 => z.1 i) h
  change 2 * v.1 i = 2 * w.1 i at hi
  omega

def parity : e7 →+ ZMod 2 where
  toFun v := v.1 0
  map_zero' := by simp
  map_add' v w := by simp

def halfVector : Vector := ![1, 1, 1, 1, -1, -1, -1, -1]

def halfRoot : e7 := ⟨halfVector, by
  constructor
  · norm_num [halfVector, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [halfVector] <;> decide⟩

@[simp] theorem parity_halfRoot : parity halfRoot = 1 := rfl

theorem parity_surjective : Function.Surjective parity := by
  intro z
  fin_cases z
  · exact ⟨0, rfl⟩
  · exact ⟨halfRoot, rfl⟩

theorem range_eq_kernel : inclusion.range = parity.ker := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change ((2 * w.1 0 : ℤ) : ZMod 2) = 0
    rw [Int.cast_mul]
    change (2 : ZMod 2) * (w.1 0 : ZMod 2) = 0
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro hv
    have h0 : (v.1 0 : ZMod 2) = 0 := hv
    have heven : ∀ i, ∃ w : ℤ, 2 * w = v.1 i := by
      intro i
      have hi : (v.1 i : ZMod 2) = 0 := (v.2.2 i).trans h0
      obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v.1 i) 2).mp hi
      exact ⟨w, hw.symm⟩
    choose w hw using heven
    have hs : 2 * (∑ i, w i) = 0 := by
      rw [Finset.mul_sum]
      simpa only [hw] using v.2.1
    have hw0 : ∑ i, w i = 0 := by omega
    refine ⟨⟨w, hw0⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact hw i

theorem index_two : inclusion.range.index = 2 := by
  rw [range_eq_kernel, AddSubgroup.index_ker]
  have hr : parity.range = ⊤ := AddMonoidHom.range_eq_top.mpr parity_surjective
  rw [hr]
  simp

end Feit.E7CoordinateLattice
