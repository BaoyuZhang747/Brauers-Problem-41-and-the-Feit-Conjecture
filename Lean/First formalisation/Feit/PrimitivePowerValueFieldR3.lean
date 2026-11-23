import Feit.CyclotomicGalois

/-!+# Cyclotomic fields detected by an actual scalar value

The input value equality in the last theorem is an auxiliary hypothesis.
This module does not construct the projector value used by the uniform
staircase argument. It proves its remaining cyclotomic arithmetic, including
signed exponents and nonzero rational rescaling.
-/

noncomputable section

namespace Feit.PrimitivePowerValueFieldR3

theorem quotient_gcd_pos {h : ℕ} (hh : 0 < h) (b : ℕ) :
    0 < h / Nat.gcd h b :=
  Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h b))
    (Nat.gcd_pos_of_pos_left b hh)

theorem primitive_pow {h : ℕ} (hh : 0 < h) {x : ℂ}
    (hx : IsPrimitiveRoot x h) (b : ℕ) :
    IsPrimitiveRoot (x ^ b) (h / Nat.gcd h b) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [(hx.isOfFinOrder hh.ne').orderOf_pow x b, ← hx.eq_orderOf]

theorem primitive_zpow {h : ℕ} (hh : 0 < h) {x : ℂ}
    (hx : IsPrimitiveRoot x h) (b : ℤ) :
    IsPrimitiveRoot (x ^ b) (h / Nat.gcd h b.natAbs) := by
  cases b with
  | ofNat b =>
      change IsPrimitiveRoot (x ^ (b : ℤ)) (h / Nat.gcd h b)
      simpa only [zpow_natCast] using primitive_pow hh hx b
  | negSucc b =>
      simpa only [Int.natAbs_negSucc, zpow_negSucc] using (primitive_pow hh hx (b + 1)).inv

/-- Rational rescaling of one actual complex value does not change its field. -/
theorem adjoin_rat_mul {x : ℂ} {c : ℚ} (hc : c ≠ 0) :
    IntermediateField.adjoin ℚ {(c : ℂ) * x} = IntermediateField.adjoin ℚ {x} := by
  simpa only [characterField, Set.range_const] using
    characterField_mul_rat_eq (fun _ : Unit => x) hc

/-- The genuine value generates precisely the cyclotomic field of its power order. -/
theorem adjoin_rat_mul_zpow {h : ℕ} (hh : 0 < h) {x : ℂ}
    (hx : IsPrimitiveRoot x h) (b : ℤ) {c : ℚ} (hc : c ≠ 0) :
    IntermediateField.adjoin ℚ {(c : ℂ) * x ^ b} =
      cyclotomicField (h / Nat.gcd h b.natAbs) := by
  rw [adjoin_rat_mul hc]
  exact (cyclotomicField_eq_adjoin_primitiveRoot
    (quotient_gcd_pos hh b.natAbs) (primitive_zpow hh hx b)).symm

theorem adjoin_rat_mul_pow {h : ℕ} (hh : 0 < h) {x : ℂ}
    (hx : IsPrimitiveRoot x h) (b : ℕ) {c : ℚ} (hc : c ≠ 0) :
    IntermediateField.adjoin ℚ {(c : ℂ) * x ^ b} =
      cyclotomicField (h / Nat.gcd h b) := by
  simpa only [Int.natAbs_natCast, zpow_natCast] using adjoin_rat_mul_zpow hh hx (b : ℤ) hc

/-- Once an actual value is known, its cyclotomic lower bound follows without
any representation-theoretic or irreducibility assumption. -/
theorem cyclotomic_le_characterField_of_value {G : Type*} (χ : G → ℂ) (g : G)
    {h : ℕ} (hh : 0 < h) {x : ℂ} (hx : IsPrimitiveRoot x h) (b : ℤ)
    {c : ℚ} (hc : c ≠ 0) (hvalue : χ g = (c : ℂ) * x ^ b) :
    cyclotomicField (h / Nat.gcd h b.natAbs) ≤ characterField χ := by
  rw [← adjoin_rat_mul_zpow hh hx b hc]
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  rw [← hvalue]
  exact mem_characterField χ g

end Feit.PrimitivePowerValueFieldR3
