import Feit.TrialityOriginalCuspidalFixityR57
import Feit.TrialityOriginalSubsystemNegativeR55

/-! Direct original conclusions for the two triality cusps. The actual
source69 family and its two degree-uniqueness consequences derive fixation;
source70's unnormalized signed families, completion and trace comparison
remain individual inputs. The same source71 algebraic subsystem constructs
the finite SL3 embedding and its positive-field covariance through R55.
The old R33 constructions supply the exact character's full stabilizer.
No Raw record, chosen normalization root or matched outcome is an input or
export. Actual adjoint-D4, family, cohomology and subsystem interpretation
remain precise cited applicability on these same carriers and maps. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalCuspidalApplicationR57
open scoped MatrixGroups
open NumberField IsDedekindDomain CyclicAutomorphismAmbient
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityOriginalSubsystemFiniteMapR55 TrialityOriginalSubsystemPrimeFieldR55

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable (F0 k : Type*) [Field F0] [Fintype F0] [Field k] [Fintype k] [Algebra F0 k]
  {p : ℕ} (hcard : Nat.card F0 = p)
  (sigma : AlgebraicClosure k →+* AlgebraicClosure k)
  (hscalarPower : ∀ a, sigma a = a ^ p)
  {G : Type*} [Group G]
  (x : Fin 6 → AlgebraicClosure k → G)
  (e : SL(3, AlgebraicClosure k) ≃* subsystem k x)
  {I : Type*} (gen : I → SL(3, AlgebraicClosure k))
  (hgen : Subgroup.closure (Set.range gen) = ⊤)
  (tau : MulAut G) (hthree : tau ^ 3 = 1)
  (hsign : ∀ i t, tau (x i t) = x i t ∨ tau (x i t) = (x i t)⁻¹)
  (F Fq : G →* G) (hF : ∀ g, F g = tau (Fq g))
  (hqparam : ∀ i, Fq (algebraicHom k x e (gen i)) =
    algebraicHom k x e (E7CoordinateLattice.specialLinearClosureFrobenius k (Fin 3) (gen i)))
  (Fp : G →* G) (hcomm : Function.Commute F Fp) (hbij : Function.Bijective Fp)
  (hpparam : ∀ i, Fp (algebraicHom k x e (gen i)) =
    algebraicHom k x e (Matrix.SpecialLinearGroup.map sigma (gen i)))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij

variable (unipotentSeries : Set (Irr (SkewFixedPoints.fixedSubgroup F)))
  (labels : (Fin 6 ⊕ Fin 2) ≃ unipotentSeries)
  (hpreserve : ∀ chi, chi ∈ unipotentSeries →
    Irr.domainConjugate (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)
      chi ∈ unipotentSeries)
  (hdegree : ∀ i : Fin 2, ∀ psi : Irr (SkewFixedPoints.fixedSubgroup F),
    psi ∈ unipotentSeries → psi.degree = (labels (Sum.inr i)).val.degree →
    psi = (labels (Sum.inr i)).val)
  (hfield : ∀ i : Fin 2, (labels (Sum.inr i)).val.field = ⊥)
  (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition
    (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (3 * f))
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (hK4 : K = cyclotomicField 4)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)))
  (hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)),
    BrauerRealisationInput H)

section Positive
local notation "chi" => Subtype.val (labels (Sum.inr (0 : Fin 2)))

variable (hprime : p.Prime) (b q0 : Kˣ) (a : ℤ)
  (hsigned : b = q0 ^ a) (hfull : (q0 : K) = (p : K) ^ (3 * f))
  (completion : FinitePlaceGalois.CompletionInput (baseField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1)
    (coefficientField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1))
  (hCarrier : BrauerRealisationInput (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1))
  (hNormal : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)))
    (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1)))
  (hQuotient : letI := CyclicLiftQuotientR14.lowerNormal (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1 (CuspidalWholeCarrierLocalR33.top_stable (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)) (Subgroup.one_mem _);
    BrauerRealisationInput ((CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1) ⧸
      (Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)))
        (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1))))
  (signed_family : ∀ v : Places (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1,
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    CuspidalSignedFrobeniusFamilyR29.Data
      (v.adicCompletion (baseField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1)) (SkewFixedPoints.fixedSubgroup F) (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (3 * f)
      (Units.map (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1 v).toMonoidHom b)
      (Units.map (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1 v).toMonoidHom q0)
      (CuspidalWholeCarrierLocalR33.localValues K (localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1 v)
        ((labels (Sum.inr (0 : Fin 2))).val) (by rw [hfield 0]; exact bot_le)))
  (trace_comparison : ∀ v : Places (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1,
    ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
    ∀ j : cyclotomicClosure →ₐ[ℚ]
      (TrialityPositiveCuspidalOriginalR33.positiveModels (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI completion v).closure,
    (∀ z : coefficientField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1,
      j (IntermediateField.inclusion (finiteAmbient (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI 1).toAmbient.field_le_closure z) =
        (TrialityPositiveCuspidalOriginalR33.positiveModels (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI completion v).coefficientEmbedding z) →
    CyclotomicVirtualTraceComparisonInputR29.Input
      (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1)
      (TrialityPositiveCuspidalOriginalR33.positiveModels (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI completion v).closure j)

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam
  hpreserve hdegree hfield recognition hAmbient hBH hK4 hprime hsigned hfull
  hCarrier hNormal hQuotient signed_family completion trace_comparison in
/-- The original positive cusp in odd characteristic, with derived fixation. -/
theorem positive_odd_matched (hodd : (2 : k) ≠ 0) :
    Nonempty (CyclotomicMatchedPairRealization S (chi).realization (characterStabilizer chi)) := by
  have hfixed := TrialityOriginalCuspidalFixityR57.cusp_fixed
    F Fp hcomm hbij unipotentSeries labels hpreserve hdegree 0
  let iota := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  have hiota : Function.Injective iota :=
    original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  have he := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam
  obtain ⟨V⟩ := TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
    phi f recognition K hK hI hK4 chi (hfield 0) hfixed p hprime
    b q0 a hsigned hfull hAmbient hCarrier hNormal hQuotient signed_family
    completion trace_comparison F0 k hcard hodd iota hiota he hBH
  exact ⟨V.realization⟩

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam
  hpreserve hdegree hfield recognition hAmbient hBH hK4 hprime hsigned hfull
  hCarrier hNormal hQuotient signed_family completion trace_comparison in
/-- The same positive cusp in characteristic two, with the original unipotent matrix. -/
theorem positive_even_matched [CharP k 2] (hp : p = 2) :
    Nonempty (CyclotomicMatchedPairRealization S (chi).realization (characterStabilizer chi)) := by
  have hfixed := TrialityOriginalCuspidalFixityR57.cusp_fixed
    F Fp hcomm hbij unipotentSeries labels hpreserve hdegree 0
  let iota := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  have hiota : Function.Injective iota :=
    original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  have he := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam
  obtain ⟨V⟩ := TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
    phi f recognition K hK hI hK4 chi (hfield 0) hfixed p hprime
    b q0 a hsigned hfull hAmbient hCarrier hNormal hQuotient signed_family
    completion trace_comparison F0 k hcard hp iota hiota he hBH
  exact ⟨V.realization⟩
end Positive

section Negative
local notation "chi" => Subtype.val (labels (Sum.inr (1 : Fin 2)))

variable (hprime : p.Prime) (b q0 : Kˣ) (a : ℤ)
  (hsigned : b = (-1 : Kˣ) * q0 ^ a) (hfull : (q0 : K) = (p : K) ^ (3 * f))
  (completion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI alpha)
      (coefficientField (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI alpha))
  (hCarrier : BrauerRealisationInput (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1))
  (hNormal : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)))
    (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1)))
  (hQuotient : letI := CyclicLiftQuotientR14.lowerNormal (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1 (CuspidalWholeCarrierLocalR33.top_stable (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij)) (Subgroup.one_mem _);
    BrauerRealisationInput ((CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1) ⧸
      (Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)))
        (CyclicLiftQuotientR14.carrier (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (⊤ : Subgroup (SkewFixedPoints.fixedSubgroup F)) 1))))
  (signed_family : TrialityNegativeOriginalR33.UniformRaw (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) (3 * f) K hK hI
    ((labels (Sum.inr (1 : Fin 2))).val) (hfield 1) p b q0)
  (trace_comparison : TrialityNegativeOriginalR33.UniformCompare (CommutingFixedRestrictionR12.automorphism F Fp hcomm hbij) K hK hI completion p)

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam
  hpreserve hdegree hfield recognition hAmbient hBH hK4 hprime hsigned hfull
  hCarrier hNormal hQuotient signed_family completion trace_comparison in
/-- The original negative cusp in odd characteristic; the normalization root and norm solution remain constructed. -/
theorem negative_odd_matched
    (L0 : Type*) [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
    (e0 : k →+* L0) (hf : 0 < f) (hsize : Nat.card k = p ^ f) (hodd : (2 : k) ≠ 0) :
    Nonempty (CyclotomicMatchedPairRealization S (chi).realization (characterStabilizer chi)) := by
  have hfixed := TrialityOriginalCuspidalFixityR57.cusp_fixed
    F Fp hcomm hbij unipotentSeries labels hpreserve hdegree 1
  let iota := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  have hiota : Function.Injective iota :=
    original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  have he : ∀ M, (phi) (iota M) = iota (Matrix.SpecialLinearGroup.map
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F0 k).toRingHom M) := by
    intro M
    rw [TrialityOriginalSubsystemNegativeR55.qFrobenius_eq F0 k]
    exact original_prime_field_covariance F0 k hcard sigma hscalarPower
      x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam M
  obtain ⟨V⟩ := TrialityNegativeOriginalR33.odd_from_uniform
    phi f recognition K hK hI hK4 chi (hfield 1) hfixed b q0 a hsigned
    hAmbient hBH completion hCarrier hNormal hQuotient p hprime hfull
    e0 hf hcard hsize hodd iota hiota he signed_family trace_comparison
  exact ⟨V.realization⟩

include hcard hscalarPower hgen hthree hsign hF hqparam hpparam
  hpreserve hdegree hfield recognition hAmbient hBH hK4 hsigned hfull
  hCarrier hNormal hQuotient signed_family completion trace_comparison in
/-- The same negative cusp in characteristic two; the trace-one choice remains internal. -/
theorem negative_even_matched [CharP k 2] (hp : p = 2)
    (hdegreeField : Module.finrank F0 k = f) :
    Nonempty (CyclotomicMatchedPairRealization S (chi).realization (characterStabilizer chi)) := by
  have hfixed := TrialityOriginalCuspidalFixityR57.cusp_fixed
    F Fp hcomm hbij unipotentSeries labels hpreserve hdegree 1
  let iota := original_finite_map k x e gen hgen tau hthree hsign F Fq hF hqparam
  have hiota : Function.Injective iota :=
    original_finite_map_injective k x e gen hgen tau hthree hsign F Fq hF hqparam
  have he := original_prime_field_covariance F0 k hcard sigma hscalarPower
    x e gen hgen tau hthree hsign F Fq hF hqparam Fp hcomm hbij hpparam
  have hq2 : (q0 : K) = (2 : K) ^ (3 * f) := by simpa only [hp, Nat.cast_ofNat] using hfull
  have hD2 : TrialityNegativeOriginalR33.UniformRaw phi (3 * f) K hK hI
      chi (hfield 1) 2 b q0 := by simpa only [hp] using signed_family
  have hC2 : TrialityNegativeOriginalR33.UniformCompare phi K hK hI completion 2 := by
    simpa only [hp] using trace_comparison
  obtain ⟨V⟩ := TrialityNegativeOriginalR33.even_from_uniform
    phi f recognition K hK hI hK4 chi (hfield 1) hfixed b q0 a hsigned
    hAmbient hBH completion hCarrier hNormal hQuotient (hcard.trans hp)
    iota hiota he hdegreeField hq2 hD2 hC2
  exact ⟨V.realization⟩
end Negative

end Feit.TrialityOriginalCuspidalApplicationR57
