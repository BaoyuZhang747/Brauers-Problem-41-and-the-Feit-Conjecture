import Feit.SourceUnequalFirstColourScalarR6
import Feit.SourceUnequalActualAdamsR6
import Feit.SourceUnequalFieldParametersR6

/-! The actual original-psi GL/GU unequal larger-colour scalar, with original
odd-q and k-coprime source hypotheses. The support filter selects delta_a
inside the genuine nested two-colour label. Normalization gives an exact
nonzero rational sign times the primitive power, without a beta-value input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalActualScalarR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteDualOrbitPowersR3 FiniteTorusCommonLevelSchurR4
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourceUnequalActualAdamsR6 SourceUnequalFirstColourScalarR6
open SourceUniformScalarArithmeticR6 ActualSourceScalarLabelsR5
open FiniteDualSupportAdamsR6 ScalarRootJoinCongruenceR3 StaircaseYoungDiagramsR2

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b)

local notation "h2kp" => SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp

def linearWeight (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) : ℂ :=
  ∏ o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b)
      (linearLabel F L p ψ k h2kp lam a b ha hb hstable),
    FiniteDualScalarExpressionsR6.orbitWeight L (scalarFrobenius F L) (Nat.card F:ℤ)
      (linear_power F L) (linear_power_conditions F)
      (commonLevel (rank k a b)) (commonLevel_pos _) (rank k a b) c o.val ^
        (if (linearLabel F L p ψ k h2kp lam a b ha hb hstable).val o.val=staircase a
          then 1 else 0)

def unitaryWeight (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) : ℂ :=
  ∏ o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b)
      (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable),
    FiniteDualScalarExpressionsR6.orbitWeight L (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_power_conditions F)
      (commonLevel (rank k a b)) (commonLevel_pos _) (rank k a b) c o.val ^
        (if (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable).val o.val=staircase a
          then 1 else 0)

variable (hab : b<a) (t : ℤ)

include hab in
theorem linear_rat_primitive (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t)
    (r : ℕ) (hr : 0<r) (c : fixedTorus (scalarFrobenius F L) 1)
    (horder : orderOf c.val=r) :
    ∃ s : ℚ, (s=1 ∨ s= -1) ∧ s≠0 ∧
      linearWeight F L p ψ k hkp hq lam a b ha hb hstable c=
        (s:ℂ)*((ψ c.val).val:ℂ)^t ∧
      IsPrimitiveRoot (((ψ c.val).val:ℂ)^t) (r/Nat.gcd r t.natAbs) := by
  let : NeZero (Nat.card F-1) := ⟨(linear_modulus_pos F).ne'⟩
  exact selected_rat_primitive F L p ψ (scalarFrobenius F L) k h2kp lam a b ha hb
    (Nat.ne_of_gt hab) hstable (Nat.card F:ℤ) (linear_power F L) (linear_cast_zero F L)
    (linear_power_conditions F) (Nat.card F-1) 1 t (Or.inl rfl)
    (linear_signed_modulus F) (modulus_parities F L p k hkp).1 hnormalized r hr c horder

include hab in
theorem unitary_rat_primitive (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)
    (r : ℕ) (hr : 0<r) (c : fixedTorus (inverseFrobenius F L) 1)
    (horder : orderOf c.val=r) :
    ∃ s : ℚ, (s=1 ∨ s= -1) ∧ s≠0 ∧
      unitaryWeight F L p ψ k hkp hq lam a b ha hb hstable c=
        (s:ℂ)*((ψ c.val).val:ℂ)^t ∧
      IsPrimitiveRoot (((ψ c.val).val:ℂ)^t) (r/Nat.gcd r t.natAbs) := by
  let : NeZero (Nat.card F+1) := ⟨(unitary_modulus_pos F).ne'⟩
  exact selected_rat_primitive F L p ψ (inverseFrobenius F L) k h2kp lam a b ha hb
    (Nat.ne_of_gt hab) hstable (-(Nat.card F:ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (unitary_power_conditions F) (Nat.card F+1) (-1) t (Or.inr rfl)
    (unitary_signed_modulus F) (modulus_parities F L p k hkp).2 hnormalized r hr c horder

end Feit.SourceUnequalActualScalarR6
