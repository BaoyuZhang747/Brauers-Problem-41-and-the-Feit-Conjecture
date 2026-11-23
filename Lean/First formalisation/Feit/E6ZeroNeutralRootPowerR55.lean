import Feit.CyclotomicStandardRoots
import Feit.E6ZeroPrescribedPowerR55
import Feit.CyclicComplexPairingR3

/-! Match the literal exponential roots in the neutral cyclic line and
the already selected upper-return phase. The original d is a^kappa,
with kappa=1 in characteristic two and kappa=p in odd characteristic.
No arbitrary primitive root is substituted for the prescribed one. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroNeutralRootPowerR55

/-- The two retained standard-root definitions have the same complex
value, so the existing power theorem applies to the unit-valued root. -/
theorem complexRoot_mul_pow_right (m n : ℕ) [NeZero m] [NeZero n] :
    CyclicComplexPairingR3.complexRoot (m * n) ^ n =
      CyclicComplexPairingR3.complexRoot m := by
  apply Units.ext
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (CanonicalCyclicExtension.primitiveRoot_mul_pow_right m n)

/-- Use the SAME standard root in the phase generator. Its dyadic power
is the literal standard root of order 24. -/
theorem standard_phase_root_power (a : ℕ) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)))) ^ (2 ^ a) =
      CyclicComplexPairingR3.complexRoot 24 := by
  have he : Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a))) =
        CyclicComplexPairingR3.complexRoot (24 * 2 ^ a) := by
    apply Units.ext
    rfl
  rw [he]
  exact complexRoot_mul_pow_right 24 (2 ^ a)

/-- Derive the required value at the actual d=a^kappa from the SAME
cyclic line's original generator value. No separate value hypothesis
at d is required. -/
theorem neutral_value
    {N : Type*} [Group N] (g : N) (lambda : Subgroup.zpowers g →* ℂˣ)
    (kappa : ℕ) [NeZero kappa]
    (hvalue : lambda ⟨g,Subgroup.mem_zpowers g⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa)) (a : ℕ) :
    lambda ((⟨g,Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) ^ kappa) =
      (Units.map cyclotomicClosure.subtype.toMonoidHom
        (CyclicNormReturnExponent.rootUnit a
          (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)))) ^ (2 ^ a) := by
  rw [map_pow,hvalue,complexRoot_mul_pow_right,standard_phase_root_power]

/-- The SAME upper-selected exponent j now gives the required lower
power on the SAME transported line. The case a=0 is included. -/
theorem neutral_prescribed_power
    {N : Type*} [Group N] (g : N) (lambda : Subgroup.zpowers g →* ℂˣ)
    (kappa : ℕ) [NeZero kappa]
    (hvalue : lambda ⟨g,Subgroup.mem_zpowers g⟩ =
      CyclicComplexPairingR3.complexRoot (24 * kappa))
    (a m : ℕ) (j : Fin (2 ^ a)) :
    (Units.map cyclotomicClosure.subtype.toMonoidHom
      (CyclicNormReturnExponent.rootUnit a
        (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a)) ^ j.val)) ^
          (m * 2 ^ a) =
      lambda (((⟨g,Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) ^ kappa) ^
        (m * j.val)) := by
  exact E6ZeroPrescribedPowerR55.prescribed_power lambda
    ((⟨g,Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) ^ kappa) a
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (24 * 2 ^ a))
    (neutral_value g lambda kappa hvalue a) m j

end Feit.E6ZeroNeutralRootPowerR55
