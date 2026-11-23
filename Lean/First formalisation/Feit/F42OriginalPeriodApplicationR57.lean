import Feit.F42OriginalAtlasInputR57
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two finite period equations required by the existing faithful ATLAS
application are arithmetic theorems. The polynomial factorizations use only
ring normalization and the primitive-root geometric sum. This removes the
separate PeriodInputs argument while preserving the designated original
ATLAS objects, character, raw table data and Brauer source. It does not
populate the separate nonfaithful quotient case. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.F42OriginalPeriodApplicationR57
open F42FaithfulTableFieldsR55

private theorem polynomial_thirteen (x : ℂ) :
    (2 * (∑ k ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), x ^ k) + 1) ^ 2 =
      13 + (∑ i ∈ Finset.range 13, x ^ i) *
        (-12 + 16 * x + 8 * x ^ 4 - 4 * x ^ 5 - 4 * x ^ 6 + 4 * x ^ 7 - 4 * x ^ 8 + 8 * x ^ 10 - 4 * x ^ 11 + 4 * x ^ 12) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_range_succ] <;> ring

private theorem polynomial_seventeen (x : ℂ) :
    (2 * (∑ k ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ), x ^ k) + 1) ^ 2 =
      17 + (∑ i ∈ Finset.range 17, x ^ i) *
        (-16 + 20 * x + 4 * x ^ 2 - 8 * x ^ 7 + 8 * x ^ 8 + 4 * x ^ 9 + 4 * x ^ 10 - 8 * x ^ 11 + 4 * x ^ 13 - 4 * x ^ 14 + 4 * x ^ 15 + 4 * x ^ 16) := by
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.sum_range_succ] <;> ring

/-- The literal 13-period identity at any primitive 13th root. -/
theorem period_thirteen (z : ℂ) (h : IsPrimitiveRoot z 13) :
    (2 * (∑ k ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ), z ^ k) + 1) ^ 2 = 13 := by
  rw [polynomial_thirteen, h.geom_sum_eq_zero (by decide), zero_mul, add_zero]

/-- The literal 17-period identity at any primitive 17th root. -/
theorem period_seventeen (z : ℂ) (h : IsPrimitiveRoot z 17) :
    (2 * (∑ k ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset ℕ), z ^ k) + 1) ^ 2 = 17 := by
  rw [polynomial_seventeen, h.geom_sum_eq_zero (by decide), zero_mul, add_zero]

/-- No arithmetic source assumption remains in the two-field package. -/
theorem periodInputs : PeriodInputs where
  thirteen := period_thirteen (zeta 13) (Complex.isPrimitiveRoot_exp 13 (by decide))
  seventeen := period_seventeen (zeta 17) (Complex.isPrimitiveRoot_exp 17 (by decide))

variable {N E : Type} [Group N] [Group E]

/-- The SAME prescribed faithful character, now without a period premise. -/
theorem original_faithful [Finite N] [Nontrivial N] [Group.IsPerfect N] [Finite E]
    (O : F42OriginalAtlasInputR57.Objects N E) (H : F42OriginalAtlasInputR57.RawInput O)
    (hB : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (rho : OrdinaryIrreducibleCharacter N) (hf : Function.Injective rho.representation) :
    Nonempty (CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer) :=
  F42OriginalAtlasInputR57.original_faithful O H periodInputs hB rho hf

end Feit.F42OriginalPeriodApplicationR57
