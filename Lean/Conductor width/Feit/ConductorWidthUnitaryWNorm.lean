import Feit.ConductorWidthUnitaryVOrbit
import Feit.ConductorWidthWeilMagnitude

/-! The norm of the genuine, constructed GU3 Weil representation is q+1.
The proof uses its proved trace-product identity and the actual q+1 vector
orbits. No exact Weil sign or character-table formula is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime]
local instance weilNormGroupFinite : Fintype (GU3 q) := Fintype.ofFinite _

theorem operator_fixed_card (g : GU3 q) :
    Nat.card {v : NaturalSpace q // operator q g v = v} =
      (q ^ 2) ^ eigenDimension q g 1 := by
  rw [← unitary_fixed_card]
  apply Nat.card_congr
  exact { toFun := fun v => ⟨v.val, v.property⟩
          invFun := fun v => ⟨v.val, v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

theorem unitary_total_inner (hq : Admissible q) :
    characterInnerProduct (unitaryLinearRepresentation q hq).character
      (unitaryLinearRepresentation q hq).character = (q + 1 : ℂ) := by
  have hp (g : GU3 q) :
      (unitaryLinearRepresentation q hq).character g *
        (unitaryLinearRepresentation q hq).character g⁻¹ =
        (Nat.card {v : NaturalSpace q // operator q g v = v} : ℂ) := by
    rw [mul_comm, unitary_linear_character_product, operator_fixed_card]
    simp only [Nat.cast_pow]
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite (GU3 q)) (inferInstance : Fintype (GU3 q))]
  simp_rw [hp]
  rw [← Nat.cast_sum, sum_fixed_vectors q hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (Nat.card (GU3 q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

end Feit.ConductorWidthUnitary
