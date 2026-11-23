import Feit.SourceScalarGaloisLabelsR5
import Mathlib.Algebra.Ring.Int.Parity

/-! The actual common torus order is even for odd signed Frobenius.
Therefore its already constructed coprime source exponent is odd. No
extension to a hypothetical larger coefficient order is required. -/

noncomputable section
namespace Feit.FiniteSourceExponentParityR6
open SourceScalarGaloisLabelsR5 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 FiniteTorusDualLabelsR3

theorem torusOrder_even (Q : ℤ) (hodd : Odd Q) (d : ℕ) :
    Even (Q ^ d - 1).natAbs := (hodd.pow.sub_odd odd_one).natAbs

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

theorem exponent_odd (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
    (hQ : (Q : L) = 0) (d : ℕ) (hd : 0 < d) (hodd : Odd Q) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Odd (exponent F L p ψ φ Q hφ hQ d hd σ) :=
  ((exponent_coprime F L p ψ φ Q hφ hQ d hd σ).coprime_dvd_right
    (even_iff_two_dvd.mp (torusOrder_even Q hodd d))).odd_of_right

theorem linear_exponent_odd (n : ℕ) (hq : Odd (Nat.card F)) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Odd (exponent F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) σ) :=
  exponent_odd F L p ψ _ _ _ _ _ _ hq.natCast σ

theorem unitary_exponent_odd (n : ℕ) (hq : Odd (Nat.card F)) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    Odd (exponent F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) σ) :=
  exponent_odd F L p ψ _ _ _ _ _ _ hq.natCast.neg σ

end Feit.FiniteSourceExponentParityR6
