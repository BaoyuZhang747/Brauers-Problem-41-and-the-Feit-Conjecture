import Feit.ConductorWidthCentralHomTrace
import Feit.ConductorWidthUnitarySmall
import Feit.ConductorWidthUnitaryWNorm

/-! The actual small central component of the genuine GU3 representation is
an ordinary irreducible, of degree q(q-1). Its literal restriction to SU3
is irreducible of the same degree. No rational-value assertion is imposed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime]
local instance : Fintype (normOne q) := Fintype.ofFinite _

def centralCharacter (hq : Admissible q) (η : Irr (normOne q)) :
    OrdinaryIrreducibleCharacter (GU3 q) :=
  ConductorWidthCentralHom.ordinary (unitaryLinearRepresentation q hq)
    (scalarHom q) (scalarHom_injective q) (scalarHom_range_central q)
    (central_irr_degree q) (centralMultiplicity_positive q hq)
    (by rw [central_irr_card, Nat.cast_add, Nat.cast_one]; exact unitary_total_inner q hq) η

theorem centralCharacter_degree (hq : Admissible q) (η : Irr (normOne q)) :
    ((centralCharacter q hq η).degree : ℤ) = centralMultiplicity q hq η :=
  ConductorWidthCentralHom.ordinary_degree _ _ _ _ _ _ _ _

theorem centralCharacter_formula (hq : Admissible q) (η : Irr (normOne q)) (g : GU3 q) :
    (centralCharacter q hq η).character g =
      (q + 1 : ℂ)⁻¹ * ∑ z : normOne q,
        η z⁻¹ * (unitaryLinearRepresentation q hq).character (g * scalar q z) := by
  have h := ConductorWidthCentralHom.ordinary_formula (unitaryLinearRepresentation q hq)
    (scalarHom q) (scalarHom_injective q) (scalarHom_range_central q)
    (central_irr_degree q) (centralMultiplicity_positive q hq)
    (by rw [central_irr_card, Nat.cast_add, Nat.cast_one]; exact unitary_total_inner q hq) η g
  change (centralCharacter q hq η).character g =
    (Nat.card (normOne q) : ℂ)⁻¹ * ∑ z : normOne q,
      η z⁻¹ * (unitaryLinearRepresentation q hq).character (g * scalar q z) at h
  simpa only [normOne_card, Nat.cast_add, Nat.cast_one] using h

def smallGUCharacter (hq : Admissible q) : OrdinaryIrreducibleCharacter (GU3 q) :=
  centralCharacter q hq (smallCentralLabel q hq)

theorem smallGUCharacter_degree (hq : Admissible q) :
    (smallGUCharacter q hq).degree = q * (q - 1) := by
  have hd := centralCharacter_degree q hq (smallCentralLabel q hq)
  rw [smallCentralLabel_multiplicity] at hd
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 3) (admissible_ge_three hq)
  exact_mod_cast (show ((smallGUCharacter q hq).degree : ℤ) = ((q * (q - 1) : ℕ) : ℤ) by
    simpa only [smallGUCharacter, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] using hd)

def smallSUCharacter (hq : Admissible q) : OrdinaryIrreducibleCharacter (SU3 q) :=
  restrictCharacter q hq (smallGUCharacter q hq)

theorem smallSUCharacter_degree (hq : Admissible q) :
    (smallSUCharacter q hq).degree = q * (q - 1) := smallGUCharacter_degree q hq

theorem smallSUCharacter_apply (hq : Admissible q) (g : SU3 q) :
    (smallSUCharacter q hq).character g =
      (smallGUCharacter q hq).character (specialInclusion q g) := rfl

end Feit.ConductorWidthUnitary
