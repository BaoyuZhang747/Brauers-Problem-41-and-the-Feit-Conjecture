import Feit.QuadraticFrobeniusDescentR2
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Ring.Parity

/-! Actual nonzero coefficients for the signed anti-diagonal Hermitian forms
on Jordan strings in `unequal_staircases.tex:113--117`. The construction works
in every characteristic, including two. Matrix adjoints are separate. -/

noncomputable section
namespace Feit.SignedHermitianStringCoefficientsR2
open QuadraticFiniteFieldTraceOneR2 QuadraticFrobeniusDescentR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

def movedScalar : K := (exists_moved_scalar F K hquad).choose

theorem movedScalar_moved : sigma F K hquad (movedScalar F K hquad) ≠ movedScalar F K hquad :=
  (exists_moved_scalar F K hquad).choose_spec

/-- A genuine nonzero skew scalar, rather than a supplied choice. -/
def skewCoefficient : K := movedScalar F K hquad - sigma F K hquad (movedScalar F K hquad)

theorem skewCoefficient_ne_zero : skewCoefficient F K hquad ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (movedScalar_moved F K hquad))

theorem skewCoefficient_sigma :
    sigma F K hquad (skewCoefficient F K hquad) = -skewCoefficient F K hquad := by
  rw [skewCoefficient, map_sub, sigma_involutive]
  abel

/-- The source coefficient c_d: a skew scalar for even d, and one for odd d. -/
def lengthCoefficient (d : ℕ) : K := if Even d then skewCoefficient F K hquad else 1

theorem lengthCoefficient_ne_zero (d : ℕ) : lengthCoefficient F K hquad d ≠ 0 := by
  unfold lengthCoefficient
  split
  · exact skewCoefficient_ne_zero F K hquad
  · exact one_ne_zero

theorem lengthCoefficient_sigma (d : ℕ) (hd : 0 < d) :
    sigma F K hquad (lengthCoefficient F K hquad d) =
      (-1 : K) ^ (d - 1) * lengthCoefficient F K hquad d := by
  by_cases he : Even d
  · have ho : Odd (d - 1) := Nat.Even.sub_odd (by omega) he (by decide : Odd 1)
    rw [lengthCoefficient, if_pos he, ho.neg_one_pow, neg_one_mul, skewCoefficient_sigma]
  · have ho : Odd d := Nat.not_even_iff_odd.mp he
    have he' : Even (d - 1) := Nat.Odd.sub_odd ho (by decide : Odd 1)
    rw [lengthCoefficient, if_neg he, map_one, he'.neg_one_pow, one_mul]

/-- The actual signed anti-diagonal entry at position i. -/
def entryCoefficient (d : ℕ) (i : Fin d) : K := lengthCoefficient F K hquad d * (-1 : K) ^ i.val

theorem entryCoefficient_ne_zero (d : ℕ) (i : Fin d) : entryCoefficient F K hquad d i ≠ 0 :=
  mul_ne_zero (lengthCoefficient_ne_zero F K hquad d) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Reversing the string conjugates exactly its actual signed coefficient. -/
theorem entryCoefficient_sigma (d : ℕ) (i : Fin d) :
    sigma F K hquad (entryCoefficient F K hquad d i) = entryCoefficient F K hquad d i.rev := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hsum : i.rev.val + i.val = d - 1 := by rw [Fin.val_rev]; omega
  have hp : (-1 : K) ^ (d - 1) = (-1 : K) ^ i.rev.val * (-1 : K) ^ i.val := by
    rw [← pow_add, hsum]
  have hs : (-1 : K) ^ i.val * (-1 : K) ^ i.val = 1 := by rw [← mul_pow]; simp
  rw [entryCoefficient, map_mul, map_pow, map_neg, map_one,
    lengthCoefficient_sigma F K hquad d hd, hp, entryCoefficient]
  calc
    ((-1 : K) ^ i.rev.val * (-1 : K) ^ i.val * lengthCoefficient F K hquad d) * (-1 : K) ^ i.val =
        lengthCoefficient F K hquad d * (-1 : K) ^ i.rev.val *
          ((-1 : K) ^ i.val * (-1 : K) ^ i.val) := by ring
    _ = _ := by rw [hs, mul_one]

theorem entryCoefficient_next (d : ℕ) (i j : Fin d) (hij : j.val = i.val + 1) :
    entryCoefficient F K hquad d j = -entryCoefficient F K hquad d i := by
  simp only [entryCoefficient, hij, pow_succ]
  ring

end Feit.SignedHermitianStringCoefficientsR2
