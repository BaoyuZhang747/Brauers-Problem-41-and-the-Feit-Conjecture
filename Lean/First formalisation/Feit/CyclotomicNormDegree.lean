import Feit.CyclotomicNormCRT
import Feit.CyclotomicGalois

/-! The literal relative cyclotomic field in the opening paragraph of
`cyclic_norm_matching.tex`, with its degree computed from the tower law. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Feit.CyclotomicNormUnit

def relativeField (B p a : ℕ) : IntermediateField ℚ (cyclotomicField (B * 2 ^ a * p)) :=
  IntermediateField.restrict (cyclotomicField_le_of_dvd (carrier_base_dvd B p a))

theorem relativeField_finrank_rat (B p a : ℕ) [NeZero (B * p)] :
    Module.finrank ℚ (relativeField B p a) = Nat.totient (B * p) := by
  unfold relativeField
  rw [← (IntermediateField.restrictAlgEquiv
    (cyclotomicField_le_of_dvd (carrier_base_dvd B p a))).toLinearEquiv.finrank_eq]
  exact cyclotomicField_finrank _

theorem relativeField_finrank {B p : ℕ} (hB : 0 < B) (hp : 0 < p)
    (htwo : 2 ∣ B) (a : ℕ) :
    Module.finrank (relativeField B p a) (cyclotomicField (B * 2 ^ a * p)) = 2 ^ a := by
  let : NeZero (B * p) := ⟨(Nat.mul_pos hB hp).ne'⟩
  let : NeZero (B * 2 ^ a * p) := ⟨(Nat.mul_pos (Nat.mul_pos hB (by positivity)) hp).ne'⟩
  have ht := Module.finrank_mul_finrank ℚ (relativeField B p a)
    (cyclotomicField (B * 2 ^ a * p))
  rw [relativeField_finrank_rat, cyclotomicField_finrank, totient_carrier htwo] at ht
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.mul_pos hB hp)) ht

theorem relativeField_galois_card {B p : ℕ} (hB : 0 < B) (hp : 0 < p)
    (htwo : 2 ∣ B) (a : ℕ) :
    Nat.card (relativeField B p a).fixingSubgroup = 2 ^ a := by
  let : NeZero (B * 2 ^ a * p) := ⟨(Nat.mul_pos (Nat.mul_pos hB (by positivity)) hp).ne'⟩
  rw [IsGalois.card_fixingSubgroup_eq_finrank]
  exact relativeField_finrank hB hp htwo a

end Feit.CyclotomicNormUnit
