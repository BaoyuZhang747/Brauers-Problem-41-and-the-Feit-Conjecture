import Feit.SourceUniformAllocationScalarR6
import Feit.SourceUniformDualSupportR6
import Feit.SourceUniformScalarArithmeticR6

/-! Original split and inverse-Frobenius uniform support weights at every
positive staircase size. The moduli q-1/q+1 and parity conditions are derived
from the actual finite field. The original psi, lambda and fixed scalar are
retained. Source normalization remains explicit; no character value is input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformActualSupportScalarR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCommonLevelSchurR4 FiniteFrobeniusPowerTransformR3
open FiniteDualOrbitPowersR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open SourceUniformAllocationScalarR6 SourceUniformScalarArithmeticR6 ActualSourceScalarLabelsR5
open FiniteDualSupportAdamsR6 ScalarRootJoinCongruenceR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (b : ℤ)

theorem linear_rat_primitive (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F - 1) 1 b)
    (h : ℕ) (hh : 0 < h) (c : fixedTorus (scalarFrobenius F L) 1)
    (horder : orderOf c.val = h) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s ≠ 0 ∧
      (∏ o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a)
        (linearDualLabel F L p ψ k hkp lam a ha hstable),
        FiniteDualScalarExpressionsR6.orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
          (linear_power F L) (linear_power_conditions F)
          (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val) =
        (s : ℂ) * ((ψ c.val).val : ℂ) ^ b ∧
      IsPrimitiveRoot (((ψ c.val).val : ℂ) ^ b) (h / Nat.gcd h b.natAbs) := by
  let : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩
  exact uniform_rat_primitive F L p ψ (scalarFrobenius F L) k hkp lam a ha hstable
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L) (linear_power_conditions F)
    (Nat.card F - 1) 1 b (Or.inl rfl) (linear_signed_modulus F)
    (modulus_parities F L p k hkp).1 hnormalized h hh c horder

theorem unitary_rat_primitive (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val = chosenRoot k (Nat.card F + 1) (-1) b)
    (h : ℕ) (hh : 0 < h) (c : fixedTorus (inverseFrobenius F L) 1)
    (horder : orderOf c.val = h) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s ≠ 0 ∧
      (∏ o : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable),
        FiniteDualScalarExpressionsR6.orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
          (unitary_power F L) (unitary_power_conditions F)
          (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val) =
        (s : ℂ) * ((ψ c.val).val : ℂ) ^ b ∧
      IsPrimitiveRoot (((ψ c.val).val : ℂ) ^ b) (h / Nat.gcd h b.natAbs) := by
  let : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
  exact uniform_rat_primitive F L p ψ (inverseFrobenius F L) k hkp lam a ha hstable
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L) (unitary_power_conditions F)
    (Nat.card F + 1) (-1) b (Or.inr rfl) (unitary_signed_modulus F)
    (modulus_parities F L p k hkp).2 hnormalized h hh c horder

end Feit.SourceUniformActualSupportScalarR6
