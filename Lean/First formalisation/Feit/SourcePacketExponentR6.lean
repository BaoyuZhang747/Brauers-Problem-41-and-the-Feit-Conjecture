import Feit.SourceScalarGaloisLabelsR5

/-! The exponent used by the Eq. 6.3 packet consumer acts on the literal
source-psi roots. Evaluate the proved pairing covariance at the source-defined
generator; then the actual torus/root equivalence covers all roots of the
common order. Any manuscript exponent with that same root action gives the
same pointwise power permutation. No exponent action is an input to the
chosen-exponent theorem, and no arbitrary primitive-root convention is used. -/

noncomputable section
namespace Feit.SourcePacketExponentR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 SourceFiniteFieldConventionR5
open SourceScalarDeterminantBridgeR5 SourceScalarGaloisLabelsR5
open TorusFourierCoefficientFieldR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d) (σ : ℂ ≃ₐ[ℚ] ℂ)

/-- Literal action on the original source root corresponding to any torus point. -/
theorem exponent_psi (x : fixedTorus φ d) :
    σ ((ψ x.val).val : ℂ) =
      ((ψ x.val).val : ℂ) ^ exponent F L p ψ φ Q hφ hQ d hd σ := by
  let g := SourceScalarTorusConventionR4.generator L p (torsionConvention F L p ψ)
    φ Q hφ hQ d hd
  have he := congrArg (fun eta : Characters φ d ℂ => (eta g : ℂ))
    (pairing_scalarPower F L p ψ φ Q hφ hQ d hd σ x)
  change (SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ d hd (x ^ exponent F L p ψ φ Q hφ hQ d hd σ) g : ℂ) =
    σ (SourceScalarTorusPairingR4.pairing L p (torsionConvention F L p ψ)
      φ Q hφ hQ d hd x g : ℂ) at he
  rw [source_pairing_generator, source_pairing_generator] at he
  simpa only [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val] using he.symm

/-- All roots of the actual positive common order have this coefficient action. -/
theorem exponent_roots (z : rootsOfUnity (Q ^ d - 1).natAbs ℂ) :
    σ (z.val : ℂ) = (z.val : ℂ) ^ exponent F L p ψ φ Q hφ hQ d hd σ := by
  obtain ⟨x, hx⟩ := (SourceScalarTorusConventionR4.rootsEquiv L p
    (torsionConvention F L p ψ) φ Q hφ hQ d hd).surjective z
  have he : (ψ x.val).val = z.val := congrArg Subtype.val hx
  rw [← he]
  exact exponent_psi F L p ψ φ Q hφ hQ d hd σ x

/-- Agreement with any common-order exponent is proved on the actual points.
The action hypothesis specifies that other exponent; it is not a packet or
congruence assumption. -/
theorem exponent_agrees_on_points (u : ℕ)
    (hu : ∀ z : rootsOfUnity (Q ^ d - 1).natAbs ℂ,
      σ (z.val : ℂ) = (z.val : ℂ) ^ u) (x : fixedTorus φ d) :
    x ^ exponent F L p ψ φ Q hφ hQ d hd σ = x ^ u := by
  let z := SourceScalarTorusConventionR4.rootsEquiv L p (torsionConvention F L p ψ)
    φ Q hφ hQ d hd x
  have hz := hu z
  change σ ((ψ x.val).val : ℂ) = ((ψ x.val).val : ℂ) ^ u at hz
  have he := (exponent_psi F L p ψ φ Q hφ hQ d hd σ x).symm.trans hz
  apply Subtype.ext
  apply ψ.injective
  apply Subtype.ext
  apply Units.ext
  simpa only [map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using he

end Feit.SourcePacketExponentR6
