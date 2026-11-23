import Feit.WeightedUnipotentSubgroupsR2
import Feit.CenteredJordanSumR2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup

/-! Cardinality, p-group structure, and actual nonidentity elements of the
constructed positive-weight unit subgroups. Their cardinality is derived
from the checked 1+X coordinates, not given as an input. -/

noncomputable section
namespace Feit.WeightedUnipotentSubgroupsR2

open WeightedMatrixFiltrationR2 MatrixWeightTracePairingR2

variable (K : Type*) {n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem card_unitSubgroup (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    Nat.card (unitSubgroup K w a ha) =
      Nat.card K ^ Module.finrank K (filtration K w a) := by
  calc
    Nat.card (unitSubgroup K w a ha) = Nat.card (filtration K w a) :=
      Nat.card_congr (oneAddEquiv K w a ha).symm
    _ = Nat.card K ^ Module.finrank K (filtration K w a) := Module.natCard_eq_pow_finrank

theorem finite_unitSubgroup [Finite K] (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    Finite (unitSubgroup K w a ha) := inferInstance

/-- The actual finite field supplies the prime-power cardinality. -/
theorem exists_prime_power_card [Finite K] (p : ℕ) [CharP K p]
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    ∃ e : ℕ, Nat.card (unitSubgroup K w a ha) = p ^ e := by
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨f, _, hcard⟩ := FiniteField.card K p
  refine ⟨(f : ℕ) * Module.finrank K (filtration K w a), ?_⟩
  rw [card_unitSubgroup, Nat.card_eq_fintype_card, hcard, pow_mul]

theorem isPGroup_unitSubgroup [Finite K] (p : ℕ) [CharP K p]
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) : IsPGroup p (unitSubgroup K w a ha) := by
  obtain ⟨e, he⟩ := exists_prime_power_card K p w a ha
  exact IsPGroup.of_card he

/-- An allowed matrix unit gives an explicit nonzero positive coordinate,
and hence two distinct elements of the actual unit subgroup. -/
theorem nontrivial_of_allowed_entry (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (i j : n) (hij : a ≤ w i - w j) : Nontrivial (unitSubgroup K w a ha) := by
  have hsingle : Matrix.single i j (1 : K) ∈ filtration K w a :=
    grade_le_filtration w a (w i - w j) hij (single_mem_grade w i j 1)
  let x : filtration K w a := ⟨Matrix.single i j 1, hsingle⟩
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg (fun z : filtration K w a => z.val i j) h
    exact one_ne_zero (by simpa only [x, Matrix.single_apply_same, Submodule.coe_zero,
      Matrix.zero_apply] using he)
  refine ⟨⟨oneAddEquiv K w a ha x, oneAddEquiv K w a ha 0, ?_⟩⟩
  intro h
  exact hx ((oneAddEquiv K w a ha).injective h)

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A centered string of length at least two supplies the actual degree-two
matrix unit, so every positive piece of degree at most two is nontrivial. -/
theorem centered_nontrivial (lengths : S → ℕ) (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2)
    (s : S) (hs : 2 ≤ lengths s) :
    Nontrivial (unitSubgroup K (CenteredJordanSumR2.weights lengths) a ha) := by
  apply nontrivial_of_allowed_entry K (CenteredJordanSumR2.weights lengths) a ha
    (⟨s, ⟨0, by omega⟩⟩ : CenteredJordanSumR2.Index lengths)
    (⟨s, ⟨1, by omega⟩⟩ : CenteredJordanSumR2.Index lengths)
  dsimp [CenteredJordanSumR2.weights, CenteredJordanStringsR2.weight]
  omega

theorem centered_U1_nontrivial (lengths : S → ℕ) (s : S) (hs : 2 ≤ lengths s) :
    Nontrivial (unitSubgroup K (CenteredJordanSumR2.weights lengths) 1 (by decide)) :=
  centered_nontrivial K lengths 1 (by decide) (by decide) s hs

theorem centered_U2_nontrivial (lengths : S → ℕ) (s : S) (hs : 2 ≤ lengths s) :
    Nontrivial (unitSubgroup K (CenteredJordanSumR2.weights lengths) 2 (by decide)) :=
  centered_nontrivial K lengths 2 (by decide) le_rfl s hs

end Feit.WeightedUnipotentSubgroupsR2
