import Feit.E8FifthBlockMatricesR37
import Feit.E8JordanTwoOrderR37
import Mathlib.Data.Nat.Prime.Basic

/-! Literal finite block assembly for the E8 table and its odd-characteristic y.
The map below is used at 2+2, 2+3 and 3+2; the existing 4+1 map is reused.
No original root embedding or product-character property is assumed here. -/
noncomputable section
namespace Feit.E8BlockCarrierMatricesR37
open scoped MatrixGroups
set_option Elab.async false

variable {k : Type*} [Field k]

def block (m n : ℕ) : SL(m, k) × SL(n, k) →* SL(m + n, k) where
  toFun x := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
    (MatrixNormCarrier.block x).val,
    (Matrix.det_reindex_self finSumFinEquiv _).trans (MatrixNormCarrier.block x).property⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (MatrixNormCarrier.block (1 : SL(m, k) × SL(n, k))).val = 1
    rw [map_one]
    exact (Matrix.reindexRingEquiv k finSumFinEquiv).map_one
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (MatrixNormCarrier.block (x * y)).val = _
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact (Matrix.reindexRingEquiv k finSumFinEquiv).map_mul _ _

theorem block_injective (m n : ℕ) : Function.Injective (block (k := k) m n) := by
  intro x y h
  apply MatrixNormCarrier.block_injective
  apply Subtype.ext
  apply (Matrix.reindexRingEquiv k finSumFinEquiv).injective
  exact congrArg Subtype.val h

theorem block_order (m n : ℕ) (x : SL(m, k)) (y : SL(n, k)) :
    orderOf (block m n (x, y)) = Nat.lcm (orderOf x) (orderOf y) := by
  rw [orderOf_injective (block m n) (block_injective m n), Prod.orderOf]

theorem block_identity_order (m n : ℕ) (x : SL(m, k)) :
    orderOf (block m n (x, (1 : SL(n, k)))) = orderOf x := by
  rw [block_order, orderOf_one]
  exact Nat.lcm_one_right _

/-- This is the printed R, not its inverse used by the retained quarter API. -/
theorem weyl_order (hodd : (2 : k) ≠ 0) :
    orderOf (SL2BruhatCoordinatesR19.weyl : SL(2, k)) = 4 := by
  simpa only [FieldPrimeCyclicTwelveMatricesR32.quarter, orderOf_inv] using
    (FieldPrimeCyclicTwelveMatricesR32.quarter_order (k := k) hodd)

def oddY : SL(5, k) := E8FifthBlockMatricesR37.blockFive
  (block 2 2 (SL2BruhatCoordinatesR19.upper (1 : k), SL2BruhatCoordinatesR19.weyl), 1)

/-- The SAME printed diag(J2,R,1) has order 4p at every odd prime p. -/
theorem oddY_order (p : ℕ) [CharP k p] (hp : Nat.Prime p) (hne : p ≠ 2) :
    orderOf (oddY : SL(5, k)) = 4 * p := by
  have hodd : (2 : k) ≠ 0 := by
    intro hz
    exact hne ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp
      ((CharP.cast_eq_zero_iff k p 2).mp hz))
  have hcop : Nat.Coprime p 4 := by
    simpa only [show 4 = 2 ^ 2 from rfl, Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ))] using
      (hp.odd_of_ne_two hne).coprime_two_right
  calc
    orderOf (oddY : SL(5, k)) =
        orderOf (block 2 2
          (SL2BruhatCoordinatesR19.upper (1 : k), SL2BruhatCoordinatesR19.weyl),
          (1 : SL(1, k))) :=
      orderOf_injective E8FifthBlockMatricesR37.blockFive
        E8FifthBlockMatricesR37.blockFive_injective _
    _ = Nat.lcm p 4 := by
      rw [Prod.orderOf, orderOf_one, Nat.lcm_one_right, block_order,
        E8JordanTwoOrderR37.jordan_two_order p, weyl_order hodd]
    _ = 4 * p := by rw [hcop.lcm_eq_mul, Nat.mul_comm]

/-- A scalar power of this SAME y is the identity, by its final coordinate. -/
theorem oddY_scalar_power (r : ℕ) (c : k)
    (h : (((oddY : SL(5, k)) ^ r) : Matrix (Fin 5) (Fin 5) k) = c • 1) :
    (oddY : SL(5, k)) ^ r = 1 := by
  let u : SL(4, k) := block 2 2
    (SL2BruhatCoordinatesR19.upper (1 : k), SL2BruhatCoordinatesR19.weyl)
  have he : (oddY : SL(5, k)) ^ r =
      E8FifthBlockMatricesR37.blockFive (u ^ r, (1 : SL(1, k))) := by
    change (E8FifthBlockMatricesR37.blockFive (u, (1 : SL(1, k)))) ^ r = _
    rw [← map_pow]
    change E8FifthBlockMatricesR37.blockFive (u ^ r, (1 : SL(1, k)) ^ r) =
      E8FifthBlockMatricesR37.blockFive (u ^ r, (1 : SL(1, k)))
    rw [one_pow]
  have hh : (E8FifthBlockMatricesR37.blockFive (u ^ r, (1 : SL(1, k))) :
      Matrix (Fin 5) (Fin 5) k) = c • 1 := by
    rw [← he]
    exact h
  have hu := (E8FifthBlockMatricesR37.block_scalar (u ^ r) c hh).2
  rw [he, hu]
  exact map_one E8FifthBlockMatricesR37.blockFive

end Feit.E8BlockCarrierMatricesR37
