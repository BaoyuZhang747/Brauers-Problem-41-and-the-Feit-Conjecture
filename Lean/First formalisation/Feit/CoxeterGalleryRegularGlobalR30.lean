import Feit.CoxeterGalleryLocalUpperR30
import Feit.G2CoxeterOriginalGlobalUpperR29
import Feit.F4CoxeterScalarNormalizationR30

/-! The regular local-to-global Coxeter upper for the seven F4 rows.
The coefficient field contains i; places above2 alone are excluded. The actual
whole cohomology and finite-map pullback remain fixed independently of alpha.
The same full E embedding, root and selected extension persist throughout. -/
noncomputable section
namespace Feit.CoxeterGalleryRegularGlobalR30
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient G2CoxeterOriginalGalleryR29
open G2CoxeterOriginalGlobalUpperR29 (Cohomology restricted_base_compatibility)

section Places
variable (K : Type*) [Field K] [NumberField K]

theorem places_above_two_finite :
    {v : HeightOneSpectrum (𝓞 K) |
      v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})}.Finite := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have h := Set.Finite.preimage HeightOneSpectrum.asIdeal_injective.injOn
    (IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) (𝓞 K))
  apply h.subset
  intro v hv
  exact ⟨v.isPrime, hv⟩

theorem exists_ternary_not_two :
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) ∧
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : (Ideal.span {(3 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 3
  obtain ⟨P, hP, hP2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 K) (Ideal.span {(3 : ℤ)})
  letI := hP
  letI := hP2
  have hp0 : Ideal.span {(3 : ℤ)} ≠ ⊥ := by simp
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P⟩
  refine ⟨v, hP2, ?_⟩
  intro hP3
  letI : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP3
  have h23 : Ideal.span {(3 : ℤ)} = Ideal.span {(2 : ℤ)} :=
    (Ideal.over_def P (Ideal.span {(3 : ℤ)})).trans
      (Ideal.over_def P (Ideal.span {(2 : ℤ)})).symm
  have hmem : (3 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    rw [← h23]
    exact Ideal.subset_span (by simp)
  norm_num [Ideal.mem_span_singleton] at hmem

end Places

universe u
variable {X Borels : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (D : Geometry (B := Borels) sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)

def sourceFieldCase (m : ℕ) : LocalGlobalSourceAmbient.FieldCase m K :=
  Or.inr (Or.inl hI)

variable (alpha : cyclotomicClosureˣ)

def finiteAmbient := LocalGlobalSourceAmbient.ambient (Ambient phi) K
  hK (alpha : cyclotomicClosure)
  (Nat.card (Ambient phi ⧸ normal phi)) Nat.card_pos
  (LocalGlobalSemidirectTheorem.quotientFieldCase phi K (sourceFieldCase K hI (orderOf phi)))

abbrev coefficientField : IntermediateField ℚ ℂ := (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field
abbrev baseField : IntermediateField ℚ (coefficientField K hK hI (sigma := sigma) (hr := hr) alpha) :=
  IntermediateField.restrict (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).base_le
abbrev Places := HeightOneSpectrum (𝓞 (baseField K hK hI (sigma := sigma) (hr := hr) alpha))

local notation "E" => coefficientField K hK hI (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField K hK hI (sigma := sigma) (hr := hr) alpha

def baseEquiv : K ≃ₐ[ℚ] Base :=
  IntermediateField.restrictAlgEquiv (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).base_le

local instance completionCharZero (v : Places K hK hI (sigma := sigma) (hr := hr) alpha) :
    CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

def localBaseEmbedding (v : Places K hK hI (sigma := sigma) (hr := hr) alpha) :
    K →ₐ[ℚ] v.adicCompletion Base :=
  ((algebraMap Base (v.adicCompletion Base)).toRatAlgHom).comp
    (baseEquiv K hK hI (sigma := sigma) (hr := hr) alpha).toAlgHom

variable {v : Places K hK hI (sigma := sigma) (hr := hr) alpha}
  (M : CyclotomicLocalKummer.LocalModel (baseField K hK hI (sigma := sigma) (hr := hr) alpha) (coefficientField K hK hI (sigma := sigma) (hr := hr) alpha) v)

local instance closureCharZero : CharZero M.closure :=
  charZero_of_injective_ringHom M.coefficientEmbedding.injective

variable (j : cyclotomicClosure →ₐ[ℚ] M.closure)
  (hj : ∀ x : (coefficientField K hK hI (sigma := sigma) (hr := hr) alpha),
    j (IntermediateField.inclusion (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
      M.coefficientEmbedding x)

include hj in
theorem original_base_compatibility (x : K) :
    j (IntermediateField.inclusion hK x) =
      algebraMap (v.adicCompletion Base) M.closure
        (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v x) := by
  exact restricted_base_compatibility E K
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).base_le
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure M j hj x

variable (xi r : Kˣ)
  (halpha : (((alpha : cyclotomicClosure) : ℂ) ^ (2 * f)) =
    (((xi : K) : ℂ) ^ (f + 1)))

include hj halpha in
theorem original_local_root_power :
    Units.map j.toMonoidHom alpha ^ (2 * f) =
      Units.map (algebraMap (v.adicCompletion Base) M.closure).toMonoidHom
        ((Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi) ^ (f + 1)) := by
  have ha : (alpha : cyclotomicClosure) ^ (2 * f) =
      IntermediateField.inclusion hK ((xi : K) ^ (f + 1)) := by
    apply Subtype.ext
    exact halpha
  apply Units.ext
  change j (alpha : cyclotomicClosure) ^ (2 * f) =
    algebraMap (v.adicCompletion Base) M.closure
      ((localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v (xi : K)) ^ (f + 1))
  rw [← map_pow, ha, original_base_compatibility K hK hI alpha M j hj]
  rw [map_pow]

/-- Same fixed coefficient factor, before every local automorphism. -/
def localEigenvalue (m : ℕ) (xi r : Kˣ) : Kˣ := xi * (r ^ 2) ^ m

include hj halpha in
theorem original_local_scale :
    G2CoxeterUniformScalarNormalizationR29.normalizingScalar f
      (Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom r)
      (Units.map j.toMonoidHom alpha) ^ (2 * f) =
    Units.map (algebraMap (v.adicCompletion Base) M.closure).toMonoidHom
      ((Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom
        (localEigenvalue K f xi r)) ^ (f + 1)) := by
  have hp := F4CoxeterScalarNormalizationR30.fixed_factor_power f 1
    (Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom r)
    (Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi)
    (Units.map j.toMonoidHom alpha)
    (original_local_root_power K hK hI alpha M j hj xi halpha)
  simpa only [pow_one, localEigenvalue, map_mul, map_pow] using hp

variable (chi : Irr (fixed sigma (2 * f)))
  (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)

include hj halpha horder in
theorem local_condition
    (C : Cohomology D (v.adicCompletion Base))
    (htrace : CoxeterGalleryLocalUpperR30.TraceRecognition D C.pullback
      (Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom
        (localEigenvalue K f xi r)) j chi)
    (hvirtual : CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) M.closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    M.LocalReturns
      (fun Y : CharacterExtensions (normal phi) (normalCharacter phi chi) =>
        LocalGlobalFiniteCharacterReturns.value E Y.val
          ((finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.character_field_le Y.val))
      (LocalGlobalFiniteCharacterReturns.unit E alpha
        (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).parameter_mem : E)
      (CyclicKummerCharacterEquations.exponent (normal phi) (generator phi) (generator_spans phi)) := by
  let iK := localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v
  have ha := original_local_root_power K hK hI alpha M j hj xi halpha
  have hs := original_local_scale K hK hI alpha M j hj xi r halpha
  obtain ⟨Y, hY⟩ := CoxeterGalleryLocalUpperR30.exists_local_extension D C.pullback
    (Units.map iK.toMonoidHom (localEigenvalue K f xi r))
    (Units.map iK.toMonoidHom xi) (Units.map iK.toMonoidHom r)
    j alpha ha hs horder chi htrace hvirtual hA hN hQ
  exact G2CoxeterLocalModelR29.localReturns_of_return E Base M
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure j hj
    (normal phi) (normalCharacter phi chi)
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.character_field_le
    (generator phi) (generator_spans phi) alpha
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).parameter_mem hA Y
    (CoxeterGalleryLocalUpperR30.localLine (Units.map iK.toMonoidHom xi) j alpha ha horder)
    (CoxeterGalleryLocalUpperR30.localLine_generator (Units.map iK.toMonoidHom xi) j alpha ha horder) hY

variable
  (models : ∀ v : Places K hK hI (sigma := sigma) (hr := hr) alpha,
    CyclotomicLocalKummer.LocalModel (baseField K hK hI (sigma := sigma) (hr := hr) alpha) (coefficientField K hK hI (sigma := sigma) (hr := hr) alpha) v)
  (cohomology : ∀ v : Places K hK hI (sigma := sigma) (hr := hr) alpha,
    ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) → Cohomology D (v.adicCompletion (baseField K hK hI (sigma := sigma) (hr := hr) alpha)))

/-- The published original trace identity, for the fixed genuine local
cohomology and every embedding compatible with the prescribed entire E.
This is the exact source boundary, not a character return hypothesis. -/
def TraceInput : Prop :=
  ∀ (v : Places K hK hI (sigma := sigma) (hr := hr) alpha)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
    (∀ x : E, j (IntermediateField.inclusion
      (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
    CoxeterGalleryLocalUpperR30.TraceRecognition D (cohomology v hv).pullback
      (Units.map (localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v).toMonoidHom
      (localEigenvalue K f xi r)) j chi

include halpha horder in
/-- The original local condition at a place away from two, with its
embedding chosen on the entire prescribed finite coefficient field. -/
theorem local_condition_of_trace
    (htrace : TraceInput D K hK hI alpha xi r chi models cohomology)
    (hvirtual : ∀ (v : Places K hK hI (sigma := sigma) (hr := hr) alpha)
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) (models v).closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi))
    (v : Places K hK hI (sigma := sigma) (hr := hr) alpha)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    LocalGlobalSemidirectTheorem.LocalCondition phi chi K hK alpha
      (sourceFieldCase K hI (orderOf phi)) models v := by
  classical
  obtain ⟨j, hj⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base (models v)
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure
  exact local_condition D K hK hI alpha (models v) j hj xi r halpha chi horder (cohomology v hv)
    (htrace v hv j hj) (hvirtual v j) hA hN hQ

include halpha horder in
/-- Original character invariance follows from one of the genuine local
cohomology models; it is not an independent source premise. -/
theorem original_invariant_of_trace
    (htrace : TraceInput D K hK hI alpha xi r chi models cohomology) :
    ∀ g : S, chi (phi g) = chi g := by
  classical
  obtain ⟨v3, hv3, hv2⟩ := exists_ternary_not_two Base
  obtain ⟨j3, hj3⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base (models v3)
    (finiteAmbient K hK hI (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure
  let iK := localBaseEmbedding K hK hI (sigma := sigma) (hr := hr) alpha v3
  have hs := original_local_scale K hK hI alpha (models v3) j3 hj3 xi r halpha
  have hinv : ∀ g : S, chi (phi g) = chi g :=
    CoxeterGalleryLocalUpperR30.original_invariant D (cohomology v3 hv2).pullback
      (Units.map iK.toMonoidHom (localEigenvalue K f xi r))
      (Units.map iK.toMonoidHom r) j3 alpha hs horder chi (htrace v3 hv2 j3 hj3)
  exact hinv

include halpha horder in
theorem original_root_power_mem :
    ((alpha : cyclotomicClosure) ^ orderOf phi : ℂ) ∈ K := by
  rw [horder]
  change (((alpha : cyclotomicClosure) : ℂ) ^ (2 * f)) ∈ K
  rw [halpha]
  exact K.pow_mem (xi : K).property (f + 1)

include halpha horder in
/-- The original all-element global extension and common quotient response.
Geck's original character field inclusion is retained as its own cited input. -/
theorem exists_returns
    (hchi : chi.field ≤ K)
    (htrace : TraceInput D K hK hI alpha xi r chi models cohomology)
    (hvirtual : ∀ (v : Places K hK hI (sigma := sigma) (hr := hr) alpha)
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) (models v).closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    ∃ Z : Irr (Ambient phi),
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          (ell (generator phi) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hlocal := local_condition_of_trace (D := D) (K := K) (hK := hK) (hI := hI) (alpha := alpha) (xi := xi) (r := r)
    (halpha := halpha) (chi := chi) (horder := horder) (models := models)
    (cohomology := cohomology) htrace hvirtual hA hN hQ
  have hinv := original_invariant_of_trace (D := D) (K := K) (hK := hK) (hI := hI) (alpha := alpha) (xi := xi) (r := r)
    (halpha := halpha) (chi := chi) (horder := horder) (models := models)
    (cohomology := cohomology) htrace
  have hpower := original_root_power_mem (sigma := sigma) (hr := hr) (K := K)
    (alpha := alpha) (xi := xi) (halpha := halpha) (horder := horder)
  let excluded := (places_above_two_finite Base).toFinset
  apply LocalGlobalSemidirectTheorem.exists_returns phi chi K hK hchi
    alpha hpower (sourceFieldCase K hI (orderOf phi)) hA hinv excluded models
  · intro v hv
    apply hlocal v
    intro hv3
    apply hv
    exact (places_above_two_finite Base).mem_toFinset.mpr hv3
  · exact Or.inl (Or.inr hI)

end Feit.CoxeterGalleryRegularGlobalR30
