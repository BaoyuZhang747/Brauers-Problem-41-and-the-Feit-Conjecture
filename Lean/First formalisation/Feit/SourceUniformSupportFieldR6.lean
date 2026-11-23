import Feit.SourceUniformActualSupportScalarR6
import Feit.PrimitivePowerValueFieldR3

/-! Downstream normalization of an actual irreducible beta value. Its
positive degree factor is the degree of an actual irreducible eta_H, and
the remaining source scalar is the literal original support product.
The value equality is an explicit OPEN intermediate hypothesis here; no
published input, final general-a conclusion or beta calculation is asserted.
The final source consumer must discharge this equality from its functional. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformSupportFieldR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCommonLevelSchurR4 FiniteDualOrbitPowersR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open ActualSourceScalarLabelsR5 FiniteDualSupportAdamsR6 ScalarRootJoinCongruenceR3

section Degree
variable {G H : Type*} [Group G] [Group H] (beta : Irr G) (etaH : Irr H)
  (z : G) (W ζ : ℂ) (δ : ℚ) (hδ : δ ≠ 0)
  (hvalue : beta z = ((etaH.degree : ℚ) * δ : ℚ) * W)
  (s : ℚ) (hs : s ≠ 0) (hW : W = (s : ℂ) * ζ)

include hδ hvalue hs hW in
theorem degree_mul_value :
    ∃ r : ℚ, r ≠ 0 ∧ beta z = (r : ℂ) * ζ := by
  refine ⟨(etaH.degree : ℚ) * δ * s,
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr etaH.degree_pos.ne') hδ) hs, ?_⟩
  rw [hvalue, hW]
  push_cast
  ring

include hδ hvalue hs hW in
theorem field_le_of_degree_mul_value (d : ℕ) (hd : 0 < d)
    (hζ : IsPrimitiveRoot ζ d) : cyclotomicField d ≤ beta.field := by
  obtain ⟨r, hr, hv⟩ := degree_mul_value beta etaH z W ζ δ hδ hvalue s hs hW
  have hf := PrimitivePowerValueFieldR3.cyclotomic_le_characterField_of_value
    (beta : G → ℂ) z hd hζ (1 : ℤ) hr (by simpa only [zpow_one] using hv)
  simpa only [Int.natAbs_one, Nat.gcd_one_right, Nat.div_one, Irr.field] using hf
end Degree

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

def linearSupportWeight (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) : ℂ :=
  ∏ o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a)
      (linearDualLabel F L p ψ k hkp lam a ha hstable),
    FiniteDualScalarExpressionsR6.orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_power_conditions F)
      (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val

def unitarySupportWeight (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) : ℂ :=
  ∏ o : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a)
      (unitaryDualLabel F L p ψ k hkp lam a ha hstable),
    FiniteDualScalarExpressionsR6.orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_power_conditions F)
      (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val

variable {G H : Type*} [Group G] [Group H] (beta : Irr G) (etaH : Irr H)
  (z : G) (δ : ℚ) (hδ : δ ≠ 0) (b : ℤ) (t : ℕ) (ht : 0 < t)

include hδ ht in
theorem linear_field_lower_of_value (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F - 1) 1 b)
    (c : fixedTorus (scalarFrobenius F L) 1) (horder : orderOf c.val = t)
    (hvalue : beta z = ((etaH.degree : ℚ) * δ : ℚ) *
      linearSupportWeight F L p ψ k hkp lam a ha hstable c) :
    cyclotomicField (t / Nat.gcd t b.natAbs) ≤ beta.field := by
  obtain ⟨s, _, hs, hw, hp⟩ := SourceUniformActualSupportScalarR6.linear_rat_primitive
    F L p ψ k hkp lam a ha b hstable hnormalized t ht c horder
  exact field_le_of_degree_mul_value beta etaH z
    (linearSupportWeight F L p ψ k hkp lam a ha hstable c) _ δ hδ hvalue s hs hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos ht b.natAbs) hp

include hδ ht in
theorem unitary_field_lower_of_value (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F + 1) (-1) b)
    (c : fixedTorus (inverseFrobenius F L) 1) (horder : orderOf c.val = t)
    (hvalue : beta z = ((etaH.degree : ℚ) * δ : ℚ) *
      unitarySupportWeight F L p ψ k hkp lam a ha hstable c) :
    cyclotomicField (t / Nat.gcd t b.natAbs) ≤ beta.field := by
  obtain ⟨s, _, hs, hw, hp⟩ := SourceUniformActualSupportScalarR6.unitary_rat_primitive
    F L p ψ k hkp lam a ha b hstable hnormalized t ht c horder
  exact field_le_of_degree_mul_value beta etaH z
    (unitarySupportWeight F L p ψ k hkp lam a ha hstable c) _ δ hδ hvalue s hs hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos ht b.natAbs) hp

end Feit.SourceUniformSupportFieldR6
