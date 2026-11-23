import Feit.ActualSourceScalarLabelsR5
import Feit.FiniteTorusGaloisOrbitsR4

/-! A complex coefficient automorphism induces one coprime power on the
actual scalar torus under the unchanged source-psi pairing. The exponent is
derived from its action on all roots of the positive order |Q^d-1|. The
pairing itself retains the signed Q^d-1. No chosen positive primitive root
is identified with the source generator. Order one permits exponent zero.
This is a finite-torus assertion, with no ambient class or manuscript support
identification and no character-formula hypotheses. -/

noncomputable section
namespace Feit.SourceScalarGaloisPowerR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open TorusFourierCoefficientFieldR3 SourceScalarDeterminantBridgeR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5

theorem fixedTorus_pow_order (L : Type*) [Field L] (φ : MulAut Lˣ)
    (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (d : ℕ) (x : fixedTorus φ d) :
    x ^ (Q ^ d - 1).natAbs = 1 := by
  apply Subtype.ext
  exact (ScalarTorusCardinalityR3.rootsEquiv L φ Q hφ d x).property

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d)

theorem pairing_value_pow_order (s x : fixedTorus φ d) :
    (dualCharacter F L p ψ φ Q hφ hQ d hd s x : ℂ) ^ (Q ^ d - 1).natAbs = 1 := by
  have he := congrArg (fun z : fixedTorus φ d =>
    (dualCharacter F L p ψ φ Q hφ hQ d hd s z : ℂ))
    (fixedTorus_pow_order L φ Q hφ d x)
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using he

theorem exists_pairing_galois_power (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : ℕ, u < (Q ^ d - 1).natAbs ∧ u.Coprime (Q ^ d - 1).natAbs ∧
      ∀ s : fixedTorus φ d,
        galoisCharacter φ d σ (dualCharacter F L p ψ φ Q hφ hQ d hd s) =
          dualCharacter F L p ψ φ Q hφ hQ d hd (s ^ u) := by
  have hpos := SourceScalarTorusConventionR4.order_pos L Q hQ d hd
  obtain ⟨u, hu, hcop, hσ⟩ := exists_root_power_action hpos
    (Complex.isPrimitiveRoot_exp (Q ^ d - 1).natAbs hpos.ne') σ
  refine ⟨u, hu, hcop, ?_⟩
  intro s
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change σ (dualCharacter F L p ψ φ Q hφ hQ d hd s x : ℂ) =
    (dualCharacter F L p ψ φ Q hφ hQ d hd (s ^ u) x : ℂ)
  rw [map_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  exact hσ _ (pairing_value_pow_order F L p ψ φ Q hφ hQ d hd s x)

omit φ Q hφ hQ d hd in
theorem exists_linear_galois_power (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : ℕ, u < ((Nat.card F : ℤ) ^ (commonLevel n) - 1).natAbs ∧
      u.Coprime ((Nat.card F : ℤ) ^ (commonLevel n) - 1).natAbs ∧
      ∀ s : fixedTorus (scalarFrobenius F L) (commonLevel n),
        galoisCharacter (scalarFrobenius F L) (commonLevel n) σ
            (linearPairing F L p ψ (commonLevel n) (commonLevel_pos n) s) =
          linearPairing F L p ψ (commonLevel n) (commonLevel_pos n) (s ^ u) :=
  exists_pairing_galois_power F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) σ

omit φ Q hφ hQ d hd in
theorem exists_unitary_galois_power (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : ℕ, u < ((-(Nat.card F : ℤ)) ^ (commonLevel n) - 1).natAbs ∧
      u.Coprime ((-(Nat.card F : ℤ)) ^ (commonLevel n) - 1).natAbs ∧
      ∀ s : fixedTorus (inverseFrobenius F L) (commonLevel n),
        galoisCharacter (inverseFrobenius F L) (commonLevel n) σ
            (unitaryPairing F L p ψ (commonLevel n) (commonLevel_pos n) s) =
          unitaryPairing F L p ψ (commonLevel n) (commonLevel_pos n) (s ^ u) :=
  exists_pairing_galois_power F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) σ

end Feit.SourceScalarGaloisPowerR5
