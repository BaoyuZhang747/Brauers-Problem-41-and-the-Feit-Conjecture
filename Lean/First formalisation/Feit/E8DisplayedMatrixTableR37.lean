import Feit.E8BlockCarrierMatricesR37
import Feit.E8SixthAndJordanThreeR37
import Feit.E8JordanFiveR37

/-! The literal original E8 matrix table, with its SAME selected carrier y.
All root embeddings and the Lang witness remain separate. -/
noncomputable section
namespace Feit.E8DisplayedMatrixTableR37
open scoped MatrixGroups
open E8BlockCarrierMatricesR37 E8FifthBlockMatricesR37
open FieldPrimeCyclicTwelveMatricesR32 E8SixthAndJordanThreeR37
set_option Elab.async false

variable {k : Type*} [Field k]

-- quarter squared is exactly the printed -I2 by the retained quarter_square.
private theorem negative_two_order (hodd : (2 : k) ≠ 0) :
    orderOf ((quarter : SL(2, k)) ^ 2) = 2 := by
  have hf : IsOfFinOrder (quarter : SL(2, k)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, quarter_four⟩
  rw [hf.orderOf_pow, quarter_order hodd]
  decide

/-- The table chooses the displayed matrix, including its characteristic cases. -/
def tableElement (p t : ℕ) : SL(5, k) :=
  if t = 1 then 1 else
  if t = 2 then
    if p = 2 then block 2 3 (SL2BruhatCoordinatesR19.upper 1, 1)
    else block 2 3 ((quarter : SL(2, k)) ^ 2, 1) else
  if t = 3 then
    if p = 3 then block 3 2 (charTwoUnipotent (0 : k), 1)
    else block 2 3 (third, 1) else
  if t = 4 then
    if p = 2 then block 3 2 (charTwoUnipotent (0 : k), 1)
    else block 2 3 (SL2BruhatCoordinatesR19.weyl, 1) else
  if t = 5 then
    if p = 5 then E8JordanFiveR37.element
    else blockFive (fifth, 1) else
  if t = 6 then
    if p = 2 then blockFive (block 2 2 (SL2BruhatCoordinatesR19.upper 1, third), 1)
    else if p = 3 then block 2 3 ((quarter : SL(2, k)) ^ 2, charTwoUnipotent 0)
    else block 2 3 (sixth, 1)
  else 1

/-- All twelve displayed characteristic rows have their prescribed order. -/
theorem tableElement_order (p t : ℕ) [CharP k p] (hp : Nat.Prime p)
    (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) :
    orderOf (tableElement (k := k) p t) = t := by
  have hodd (hne : p ≠ 2) : (2 : k) ≠ 0 := by
    intro hz
    exact hne ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp
      ((CharP.cast_eq_zero_iff k p 2).mp hz))
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [tableElement]
  · by_cases h2 : p = 2
    · subst p
      simpa [tableElement] using
        (block_identity_order 2 3 (SL2BruhatCoordinatesR19.upper (1 : k))).trans
          (E8JordanTwoOrderR37.jordan_two_order 2)
    · simpa [tableElement, h2] using
        (block_identity_order 2 3 ((quarter : SL(2, k)) ^ 2)).trans
          (negative_two_order (hodd h2))
  · by_cases h3 : p = 3
    · subst p
      simpa [tableElement] using
        (block_identity_order 3 2 (charTwoUnipotent (0 : k))).trans jordan_three_order
    · simpa [tableElement, h3] using
        (block_identity_order 2 3 (third : SL(2, k))).trans third_order
  · by_cases h2 : p = 2
    · subst p
      simpa [tableElement] using
        (block_identity_order 3 2 (charTwoUnipotent (0 : k))).trans (charTwo_order 0)
    · simpa [tableElement, h2] using
        (block_identity_order 2 3 (SL2BruhatCoordinatesR19.weyl : SL(2, k))).trans
          (weyl_order (hodd h2))
  · by_cases h5 : p = 5
    · subst p
      simpa [tableElement] using (E8JordanFiveR37.element_order_five (k := k))
    · simpa [tableElement, h5] using (fifth_block_order (k := k))
  · by_cases h2 : p = 2
    · subst p
      change orderOf (blockFive
        (block 2 2 (SL2BruhatCoordinatesR19.upper (1 : k), third), (1 : SL(1, k)))) = 6
      rw [orderOf_injective blockFive blockFive_injective, Prod.orderOf,
        orderOf_one, Nat.lcm_one_right, block_order,
        E8JordanTwoOrderR37.jordan_two_order 2, third_order]
      decide
    · by_cases h3 : p = 3
      · subst p
        change orderOf (block 2 3 ((quarter : SL(2, k)) ^ 2, charTwoUnipotent 0)) = 6
        rw [block_order, negative_two_order (hodd h2), jordan_three_order]
        decide
      · simpa [tableElement, h2, h3] using
          (block_identity_order 2 3 (sixth : SL(2, k))).trans (sixth_order (hodd h2))

def carrierElement (p : ℕ) : SL(5, k) :=
  if p = 2 then E8JordanFiveR37.element else oddY

/-- The printed y has order eight for p=2, and 4p for every odd prime. -/
theorem carrierElement_order (p : ℕ) [CharP k p] (hp : Nat.Prime p) :
    orderOf (carrierElement (k := k) p) = if p = 2 then 8 else 4 * p := by
  by_cases h2 : p = 2
  · subst p
    simpa [carrierElement] using (E8JordanFiveR37.element_order_eight (k := k))
  · simpa [carrierElement, h2] using (oddY_order (k := k) p hp h2)

/-- Scalar powers of the SAME printed y are the identity in either case. -/
theorem carrierElement_scalar_power (p r : ℕ) (c : k)
    (h : (((carrierElement (k := k) p) ^ r) : Matrix (Fin 5) (Fin 5) k) = c • 1) :
    (carrierElement (k := k) p) ^ r = 1 := by
  by_cases h2 : p = 2
  · simpa only [carrierElement, if_pos h2] using
      (E8JordanFiveR37.scalar_power_eq_one r c (by simpa only [carrierElement, if_pos h2, Matrix.SpecialLinearGroup.coe_pow] using h))
  · simpa only [carrierElement, if_neg h2] using
      (oddY_scalar_power r c (by simpa only [carrierElement, if_neg h2] using h))

end Feit.E8DisplayedMatrixTableR37
