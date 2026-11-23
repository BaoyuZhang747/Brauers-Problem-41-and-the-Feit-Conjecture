import Feit.CenteredUnitaryScalarCentralizerR3
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Power-image indices in the actual field-unit and quadratic norm-one groups.
The general cyclic-group theorem is reused from mathlib. The norm-one carrier
is exactly the scalar group used by the constructed unitary centralizer.
This calculates finite determinant-image indices; it makes no algebraic-orbit
or rational-conjugacy assertion. -/

noncomputable section
namespace Feit.FiniteFieldPowerIndexR3
open QuadraticFiniteFieldTraceOneR2 CenteredUnitaryScalarCentralizerR3

/-- The split scalar group has the actual q-1 power-image index. -/
theorem units_power_index (F : Type*) [Field F] [Finite F] (k : ℕ) :
    (powMonoidHom k : Fˣ →* Fˣ).range.index = Nat.gcd k (Nat.card F - 1) := by
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.gcd_comm]

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- On actual quadratic field units, conjugate product is the q+1 power. -/
theorem conjugateProduct_eq_power :
    conjugateProduct F K hquad = (powMonoidHom (Nat.card F + 1) : Kˣ →* Kˣ) := by
  ext c
  change sigma F K hquad (c : K) * (c : K) = (c : K) ^ (Nat.card F + 1)
  rw [sigma_apply, pow_succ]

/-- The actual unitary scalar carrier is the literal q+1 power kernel. -/
theorem normOneUnits_eq_power_kernel :
    normOneUnits F K hquad = (powMonoidHom (Nat.card F + 1) : Kˣ →* Kˣ).ker := by
  unfold normOneUnits
  rw [conjugateProduct_eq_power]

/-- Exact cardinality, proved from the quadratic extension and cyclic field units. -/
theorem normOneUnits_card : Nat.card (normOneUnits F K hquad) = Nat.card F + 1 := by
  let : Finite K := finite_extension F K hquad
  rw [normOneUnits_eq_power_kernel, IsCyclic.card_powMonoidHom_ker, Nat.card_units,
    card_eq F K hquad]
  apply Nat.gcd_eq_right
  refine ⟨Nat.card F - 1, ?_⟩
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  have hq2 : 1 ≤ Nat.card F ^ 2 := Nat.pow_pos Nat.card_pos
  have hsub := Nat.sub_add_cancel hq
  have hsub2 := Nat.sub_add_cancel hq2
  nlinarith

/-- The unitary scalar power image has the actual gcd(k,q+1) index. -/
theorem normOneUnits_power_index (k : ℕ) :
    (powMonoidHom k : normOneUnits F K hquad →* normOneUnits F K hquad).range.index =
      Nat.gcd k (Nat.card F + 1) := by
  let : Finite K := finite_extension F K hquad
  rw [IsCyclic.index_powMonoidHom_range, normOneUnits_card, Nat.gcd_comm]

end Feit.FiniteFieldPowerIndexR3
