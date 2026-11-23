import Feit.SourceUnequalActualScalarR6
import Feit.SourceUniformSupportFieldR6

/-! Field lower bounds from the literal larger-colour scalar of the original
unequal label. The actual beta-value identity is an explicit OPEN intermediate
hypothesis, not a published input and not a conclusion of this file. The
consumer must discharge it from the genuine character functional. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnequalSupportFieldR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUniformRootCosetR6
open ScalarRootJoinCongruenceR3 SourceUnequalActualScalarR6

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (hab : b<a)
  {G H : Type*} [Group G] [Group H] (beta : Irr G) (etaH : Irr H)
  (z : G) (δ : ℚ) (hδ : δ≠0) (t : ℤ) (r : ℕ) (hr : 0<r)

include hab hδ hr in
theorem linear_field_lower_of_value (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t)
    (c : fixedTorus (scalarFrobenius F L) 1) (horder : orderOf c.val=r)
    (hvalue : beta z = ((etaH.degree : ℚ)*δ : ℚ)*
      linearWeight F L p ψ k hkp hq lam a b ha hb hstable c) :
    cyclotomicField (r/Nat.gcd r t.natAbs) ≤ beta.field := by
  obtain ⟨s, _, hs, hw, hp⟩ := linear_rat_primitive F L p ψ k hkp hq lam a b ha hb
    hab t hstable hnormalized r hr c horder
  exact SourceUniformSupportFieldR6.field_le_of_degree_mul_value beta etaH z
    (linearWeight F L p ψ k hkp hq lam a b ha hb hstable c) _ δ hδ hvalue s hs hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos hr t.natAbs) hp

include hab hδ hr in
theorem unitary_field_lower_of_value (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)
    (c : fixedTorus (inverseFrobenius F L) 1) (horder : orderOf c.val=r)
    (hvalue : beta z = ((etaH.degree : ℚ)*δ : ℚ)*
      unitaryWeight F L p ψ k hkp hq lam a b ha hb hstable c) :
    cyclotomicField (r/Nat.gcd r t.natAbs) ≤ beta.field := by
  obtain ⟨s, _, hs, hw, hp⟩ := unitary_rat_primitive F L p ψ k hkp hq lam a b ha hb
    hab t hstable hnormalized r hr c horder
  exact SourceUniformSupportFieldR6.field_le_of_degree_mul_value beta etaH z
    (unitaryWeight F L p ψ k hkp hq lam a b ha hb hstable c) _ δ hδ hvalue s hs hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos hr t.natAbs) hp

end Feit.SourceUnequalSupportFieldR6
