import Feit.TrialityNegativeOriginalR33

/-! Source adapters for the SAME negative original triality cusp. The
signed full-period family is uniform over coefficient extensions, exactly
as required by the existing normalization construction. Neither a root,
a norm solution, a normalized return, nor any matched witness is an input.
The original eight-character union can bind these inputs to its [-1] entry. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNegativeOriginalRawR44
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open scoped MatrixGroups

variable {S : Type*} [Group S] [Fintype S]

/-- Exact negative full-period and completion source for the original chi. -/
structure NegativeRaw (phi : MulAut S) (f : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
    (chi : Irr S) (p : ℕ) where
  field_four : K = cyclotomicField 4
  rational : chi.field = ⊥
  fixed : ∀ s, chi (phi s) = chi s
  prime : p.Prime
  b : Kˣ
  q0 : Kˣ
  exponent : ℤ
  signed_power : b = (-1 : Kˣ) * q0 ^ exponent
  full_period : (q0 : K) = (p : K) ^ (3 * f)
  completion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField phi K hK hI alpha)
      (coefficientField phi K hK hI alpha)
  brauer_carrier : BrauerRealisationInput (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)
  brauer_normal : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S))
    (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1))
  brauer_quotient : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
    BrauerRealisationInput ((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1) ⧸
      (Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S))
        (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)))
  signed_family : TrialityNegativeOriginalR33.UniformRaw phi (3 * f) K hK hI
    chi rational p b q0
  trace_comparison : TrialityNegativeOriginalR33.UniformCompare phi K hK hI completion p

/-- The original odd SL3 field/norm source; the norm solution is constructed. -/
structure NegativeOddRaw (phi : MulAut S) (f : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S) (p : ℕ)
    (F k L : Type*) [Field F] [Finite F] [Field k] [Finite k]
    [Algebra F k] [Algebra.IsAlgebraic F k] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    extends NegativeRaw phi f K hK hI chi p where
  algebraic_closure_embedding : k →+* L
  positive_exponent : 0 < f
  prime_field_card : Nat.card F = p
  extension_card : Nat.card k = p ^ f
  odd_characteristic : (2 : k) ≠ 0
  embedding : SL(3, k) →* S
  embedding_injective : Function.Injective embedding
  frobenius : ∀ M, phi (embedding M) = embedding (Matrix.SpecialLinearGroup.map
    (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F k).toRingHom M)

/-- The original even SL3 field/norm source; the trace-one choice is constructed. -/
structure NegativeEvenRaw (phi : MulAut S) (f : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S)
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k]
    [Algebra F k] [CharP k 2]
    extends NegativeRaw phi f K hK hI chi 2 where
  prime_field_card : Nat.card F = 2
  extension_degree : Module.finrank F k = f
  embedding : SL(3, k) →* S
  embedding_injective : Function.Injective embedding
  frobenius : ∀ M, phi (embedding M) = embedding (Matrix.SpecialLinearGroup.map
    (TrialityUnipotentEvenNormR33.sigma (F := F) (k := k)).toRingHom M)

variable (phi : MulAut S) (f : ℕ)
  (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S)
  (hA : BrauerRealisationInput (Ambient phi))
  (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)

include A in
/-- Produce the SAME original negative-cusp witness in odd characteristic. -/
theorem negative_odd_raw (p : ℕ)
    (F k L : Type*) [Field F] [Finite F] [Field k] [Finite k]
    [Algebra F k] [Algebra.IsAlgebraic F k] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (R : NegativeOddRaw phi f K hK hI chi p F k L) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact TrialityNegativeOriginalR33.odd_from_uniform
    phi f A K hK hI R.field_four chi R.rational R.fixed
    R.b R.q0 R.exponent R.signed_power hA hBH R.completion
    R.brauer_carrier R.brauer_normal R.brauer_quotient
    p R.prime R.full_period R.algebraic_closure_embedding R.positive_exponent
    R.prime_field_card R.extension_card R.odd_characteristic
    R.embedding R.embedding_injective R.frobenius R.signed_family R.trace_comparison

include A in
/-- Produce the SAME original negative-cusp witness in characteristic two. -/
theorem negative_even_raw
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    (R : NegativeEvenRaw phi f K hK hI chi F k) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact TrialityNegativeOriginalR33.even_from_uniform
    phi f A K hK hI R.field_four chi R.rational R.fixed
    R.b R.q0 R.exponent R.signed_power hA hBH R.completion
    R.brauer_carrier R.brauer_normal R.brauer_quotient
    R.prime_field_card R.embedding R.embedding_injective R.frobenius
    R.extension_degree R.full_period R.signed_family R.trace_comparison

end Feit.TrialityNegativeOriginalRawR44
