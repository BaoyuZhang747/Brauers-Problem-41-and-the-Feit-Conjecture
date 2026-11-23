import Feit.TrialityPositiveCuspidalOriginalR33

/-! Source adapter for the SAME positive original triality cusp. The raw
full-period signed cohomology, completion comparison and literal SL3 source
are kept visible. The fixed order-four element, lower line, upper extension
and matched characters are outputs of the existing R33 construction. This
adapter is for attachment to the original eight-character unipotent union;
it does not add an independent hypothesis asserting its conclusion. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityPositiveOriginalRawR44
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open scoped MatrixGroups

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable {S : Type*} [Group S] [Fintype S]

/-- The cited positive full-period source, on the original character itself. -/
structure PositiveRaw (phi : MulAut S) (f : ℕ)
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
  signed_power : b = q0 ^ exponent
  full_period : (q0 : K) = (p : K) ^ (3 * f)
  completion : FinitePlaceGalois.CompletionInput (baseField phi K hK hI 1)
    (coefficientField phi K hK hI 1)
  brauer_carrier : BrauerRealisationInput (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)
  brauer_normal : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S))
    (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1))
  brauer_quotient : letI := CyclicLiftQuotientR14.lowerNormal phi (⊤ : Subgroup S) 1 (CuspidalWholeCarrierLocalR33.top_stable phi) (Subgroup.one_mem _)
    BrauerRealisationInput ((CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1) ⧸
      (Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S))
        (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)))
  signed_family : ∀ v : Places phi K hK hI 1,
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    CuspidalSignedFrobeniusFamilyR29.Data
      (v.adicCompletion (baseField phi K hK hI 1)) S phi (3 * f)
      (Units.map (localBaseEmbedding phi K hK hI 1 v).toMonoidHom b)
      (Units.map (localBaseEmbedding phi K hK hI 1 v).toMonoidHom q0)
      (CuspidalWholeCarrierLocalR33.localValues K (localBaseEmbedding phi K hK hI 1 v)
        chi (by rw [rational]; exact bot_le))
  trace_comparison : ∀ v : Places phi K hK hI 1,
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ j : cyclotomicClosure →ₐ[ℚ]
      (TrialityPositiveCuspidalOriginalR33.positiveModels phi K hK hI completion v).closure,
    (∀ x : coefficientField phi K hK hI 1,
      j (IntermediateField.inclusion (finiteAmbient phi K hK hI 1).toAmbient.field_le_closure x) =
        (TrialityPositiveCuspidalOriginalR33.positiveModels phi K hK hI completion v).coefficientEmbedding x) →
    CyclotomicVirtualTraceComparisonInputR29.Input
      (CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1)
      (TrialityPositiveCuspidalOriginalR33.positiveModels phi K hK hI completion v).closure j

/-- Literal odd-characteristic SL3 embedding and Frobenius restriction. -/
structure PositiveOddRaw (phi : MulAut S) (f : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S) (p : ℕ)
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
    extends PositiveRaw phi f K hK hI chi p where
  prime_field_card : Nat.card F = p
  odd_characteristic : (2 : k) ≠ 0
  embedding : SL(3, k) →* S
  embedding_injective : Function.Injective embedding
  frobenius : ∀ M, phi (embedding M) = embedding (Matrix.SpecialLinearGroup.map
    (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M)

/-- Literal characteristic-two SL3 embedding and Frobenius restriction. -/
structure PositiveEvenRaw (phi : MulAut S) (f : ℕ)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S) (p : ℕ)
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    extends PositiveRaw phi f K hK hI chi p where
  prime_field_card : Nat.card F = p
  prime_two : p = 2
  embedding : SL(3, k) →* S
  embedding_injective : Function.Injective embedding
  frobenius : ∀ M, phi (embedding M) = embedding (Matrix.SpecialLinearGroup.map
    (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv.toRingHom M)

variable (phi : MulAut S) (f : ℕ)
  (A : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (chi : Irr S) (p : ℕ)
  (hA : BrauerRealisationInput (Ambient phi))
  (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)

include A in
/-- Derive the original positive-cusp witness from its odd raw source. -/
theorem positive_odd_raw
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
    (R : PositiveOddRaw phi f K hK hI chi p F k) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
    phi f A K hK hI R.field_four chi R.rational R.fixed p R.prime
    R.b R.q0 R.exponent R.signed_power R.full_period hA
    R.brauer_carrier R.brauer_normal R.brauer_quotient R.signed_family
    R.completion R.trace_comparison F k R.prime_field_card R.odd_characteristic
    R.embedding R.embedding_injective R.frobenius hBH

include A in
/-- Derive the original positive-cusp witness from its even raw source. -/
theorem positive_even_raw
    (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k] [CharP k 2]
    (R : PositiveEvenRaw phi f K hK hI chi p F k) :
    Nonempty (TrialityUnipotentConclusionR33.Witness phi chi hA hBH) := by
  exact TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
    phi f A K hK hI R.field_four chi R.rational R.fixed p R.prime
    R.b R.q0 R.exponent R.signed_power R.full_period hA
    R.brauer_carrier R.brauer_normal R.brauer_quotient R.signed_family
    R.completion R.trace_comparison F k R.prime_field_card R.prime_two
    R.embedding R.embedding_injective R.frobenius hBH

end Feit.TrialityPositiveOriginalRawR44
