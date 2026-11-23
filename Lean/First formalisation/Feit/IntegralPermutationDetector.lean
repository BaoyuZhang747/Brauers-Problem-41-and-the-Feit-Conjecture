import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# The odd fixed coefficient in an integral permutation lattice

The first step of both extension-field detectors is an integral permutation
lattice argument. Here a weighted fixed-point argument over Z/2 proves the
underlying matrix statement using the actual inverse coefficient identity.
No ordinary or Brauer decomposition matrix is asserted to exist here.
-/

noncomputable section
namespace Feit.IntegralPermutationDetector

open scoped BigOperators

variable {P B C : Type*} [Group P] [MulAction P B] [MulAction P C]

/-- A fixed point of odd total weight for a 2-group action can be chosen
with nonzero weight. The action on the support is constructed explicitly. -/
theorem exists_fixed_of_weight_sum_one [Fintype C]
    (hP : IsPGroup 2 P) (w : C → ZMod 2)
    (hinv : ∀ (p : P) c, w (p • c) = w c) (hsum : ∑ c, w c = 1) :
    ∃ c : C, (∀ p : P, p • c = c) ∧ w c = 1 := by
  classical
  let W := {c : C // w c = 1}
  let : MulAction P W := {
    smul p c := ⟨p • c.val, (hinv p c.val).trans c.property⟩
    one_smul c := Subtype.ext (one_smul P c.val)
    mul_smul p q c := Subtype.ext (mul_smul p q c.val) }
  have hcount : (Nat.card W : ZMod 2) = 1 := by
    rw [Nat.card_eq_fintype_card]
    change (Fintype.card {c : C // w c = 1} : ZMod 2) = 1
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    conv_rhs => rw [← hsum]
    apply Finset.sum_congr rfl
    intro c _
    generalize w c = z
    fin_cases z
    · change (if (0 : ZMod 2) = 1 then 1 else 0) = 0
      simp
    · change (if (1 : ZMod 2) = 1 then 1 else 0) = 1
      simp
  have hn : ¬ 2 ∣ Nat.card W := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff (Nat.card W) 2).mpr h
    exact zero_ne_one (hz.symm.trans hcount)
  obtain ⟨c, hc⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card W hn
  exact ⟨c.val, fun p => congrArg Subtype.val (hc p), c.property⟩

/-- Integer weights of odd total sum have an odd weight at an actual fixed
point. This also applies to products of change-of-basis coefficients. -/
theorem exists_fixed_odd_weight [Fintype C]
    (hP : IsPGroup 2 P) (w : C → ℤ)
    (hinv : ∀ (p : P) c, w (p • c) = w c) (hsum : Odd (∑ c, w c)) :
    ∃ c : C, (∀ p : P, p • c = c) ∧ Odd (w c) := by
  obtain ⟨c, hc, hw⟩ := exists_fixed_of_weight_sum_one hP
    (fun c => (w c : ZMod 2)) (fun p c => by rw [hinv])
    (by simpa only [Int.cast_sum] using hsum.intCast_zmod_two)
  exact ⟨c, hc, ZMod.intCast_eq_one_iff_odd.mp hw⟩

/-- An equivariant integral matrix with an equivariant inverse has an odd
coefficient at a fixed column in every fixed row. Only the required diagonal
inverse identity is used, so the theorem applies to any actual integral
change of permutation basis. -/
theorem exists_fixed_odd_coefficient [Fintype C]
    (hP : IsPGroup 2 P) (a : B → C → ℤ) (b : C → B → ℤ)
    (ha : ∀ (p : P) i j, a (p • i) (p • j) = a i j)
    (hb : ∀ (p : P) j i, b (p • j) (p • i) = b j i)
    (i : B) (hi : ∀ p : P, p • i = i)
    (hdiag : ∑ j, a i j * b j i = 1) :
    ∃ j : C, (∀ p : P, p • j = j) ∧ Odd (a i j) := by
  have hw : ∀ (p : P) j, a i (p • j) * b (p • j) i = a i j * b j i := by
    intro p j
    have h₁ := ha p i j
    have h₂ := hb p j i
    rw [hi] at h₁ h₂
    rw [h₁, h₂]
  obtain ⟨j, hj, hwj⟩ := exists_fixed_odd_weight hP (fun j => a i j * b j i)
    hw (hdiag.symm ▸ odd_one)
  exact ⟨j, hj, (Int.odd_mul.mp hwj).1⟩

end Feit.IntegralPermutationDetector
