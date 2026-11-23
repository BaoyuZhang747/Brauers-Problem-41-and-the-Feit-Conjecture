import Feit.SourceScalarTorusConventionR4

/-! Perfect scalar-torus pairings with the source-given psi and signed
exponential generators. Actual norm inflation is adjoint to actual
inclusion. No finite-generator choice is identified with psi by assumption. -/

noncomputable section
namespace Feit.SourceScalarTorusPairingR4
open FiniteTorusCharacterFourierR3 ScalarTorusNormDivisorsR3
open SourceScalarTorusConventionR4

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : PrimeToRootConventionR4.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

def pairing (d : ℕ) (hd : 0 < d) : fixedTorus φ d ≃* (fixedTorus φ d →* ℂˣ) := by
  letI : NeZero (Q ^ d - 1).natAbs := ⟨(order_pos L Q hQ d hd).ne'⟩
  letI : Finite (fixedTorus φ d) :=
    Finite.of_injective _ (rootsEquiv L p ψ φ Q hφ hQ d hd).injective
  exact CyclicComplexPairingR3.pairingEquiv
    (generator L p ψ φ Q hφ hQ d hd) (generator_generates L p ψ φ Q hφ hQ d hd)
    (character L p ψ φ Q hφ hQ d hd) (character_injective L p ψ φ Q hφ hQ d hd)

theorem pairing_generator (d : ℕ) (hd : 0 < d) (a : fixedTorus φ d) :
    pairing L p ψ φ Q hφ hQ d hd a (generator L p ψ φ Q hφ hQ d hd) =
      character L p ψ φ Q hφ hQ d hd a :=
  CyclicComplexPairingR3.character_generator _
    (generator_generates L p ψ φ Q hφ hQ d hd) _ _

theorem pairing_exponents (d : ℕ) (hd : 0 < d) (i j : ℤ) :
    pairing L p ψ φ Q hφ hQ d hd (generator L p ψ φ Q hφ hQ d hd ^ i)
      (generator L p ψ φ Q hφ hQ d hd ^ j) =
      SignedComplexRootsR4.root (Q ^ d - 1) ^ (i*j) := by
  change CyclicComplexPairingR3.pairingHom _
    (generator_generates L p ψ φ Q hφ hQ d hd) _ _ _ = _
  rw [CyclicComplexPairingR3.pairing_exponents, character_generator]

theorem pairing_exponential (d : ℕ) (hd : 0 < d) (i j : ℤ) :
    (pairing L p ψ φ Q hφ hQ d hd (generator L p ψ φ Q hφ hQ d hd ^ i)
      (generator L p ψ φ Q hφ hQ d hd ^ j) : ℂ) =
      Complex.exp ((i*j : ℤ) * (2 * Real.pi * Complex.I / (Q ^ d - 1))) := by
  rw [pairing_exponents]
  simp only [Units.val_zpow_eq_zpow_val, SignedComplexRootsR4.root, Units.val_mk0,
    Complex.exp_int_mul, Int.cast_sub, Int.cast_pow, Int.cast_one]

theorem norm_compat (M d : ℕ) (hM : 0 < M) (hd : 0 < d) (hdiv : d ∣ M)
    (a : fixedTorus φ d) :
    pairing L p ψ φ Q hφ hQ M hM (DivisorTorusPairingR4.inclusion φ d M hdiv a) =
      (pairing L p ψ φ Q hφ hQ d hd a).comp (normTo φ M d hdiv) := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (generator_generates L p ψ φ Q hφ hQ M hM) _ _).mpr
  change pairing L p ψ φ Q hφ hQ M hM _ (generator L p ψ φ Q hφ hQ M hM) =
    pairing L p ψ φ Q hφ hQ d hd a (normTo φ M d hdiv (generator L p ψ φ Q hφ hQ M hM))
  rw [norm_generator L p ψ φ Q hφ hQ M d hM hd hdiv,
    pairing_generator, pairing_generator,
    character_inclusion L p ψ φ Q hφ hQ M d hM hd hdiv]

end Feit.SourceScalarTorusPairingR4
