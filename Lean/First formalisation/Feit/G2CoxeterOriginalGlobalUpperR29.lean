import Feit.G2CoxeterLocalModelR29
import Feit.G2CoxeterOriginalNormalizationRootR29
import Feit.NumberFieldTwoThreePlacesR29

/-! The original Coxeter cohomology at every place away from three gives
the actual global character extension. The local Hc2 spaces and geometric
pullbacks are fixed before any coefficient automorphism. Compatibility uses
the prescribed embedding on the full finite field of character values.
No local return, extension, invariance or normalized period is a source input. -/
noncomputable section
namespace Feit.G2CoxeterOriginalGlobalUpperR29
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient G2CoxeterOriginalGalleryR29

universe u
variable {X Borels : Type*} [Group X] {sigma : X →* X} {f : ℕ} {hr : 0 < 2 * f}
  [Finite (fixed sigma (2 * f))]
  (D : Geometry (B := Borels) sigma f hr)

/-- Only the actual whole cohomology space and finite geometric pullback.
The literal eigenkernel and its scalar, inverse period and action are derived
by EigenspacePullback. Authentic Hc2 provenance is the cited interpretation. -/
structure Cohomology (Kv : Type*) [Field Kv] where
  space : Type u
  [addCommGroup : AddCommGroup space]
  [module : Module Kv space]
  [finiteDimensional : FiniteDimensional Kv space]
  pullback : (G2CoxeterEigenspacePullbackR29.admissible D)ᵐᵒᵖ →* Module.End Kv space

attribute [instance] Cohomology.addCommGroup Cohomology.module Cohomology.finiteDimensional

/-- A restriction identification checked before the canonical ambient-field
choice is substituted. Both sides use the same prescribed completion model. -/
theorem restricted_base_compatibility
    (E' K' : IntermediateField ℚ ℂ) [NumberField E']
    (hKE : K' ≤ E') [NumberField (IntermediateField.restrict hKE)]
    (hEQ : E' ≤ cyclotomicClosure)
    {v' : HeightOneSpectrum (𝓞 (IntermediateField.restrict hKE))}
    (M' : CyclotomicLocalKummer.LocalModel (IntermediateField.restrict hKE) E' v')
    [CharZero M'.closure]
    (j' : cyclotomicClosure →ₐ[ℚ] M'.closure)
    (hj' : ∀ x : E', j' (IntermediateField.inclusion hEQ x) = M'.coefficientEmbedding x)
    (x : K') :
    j' (IntermediateField.inclusion (hKE.trans hEQ) x) =
      algebraMap (v'.adicCompletion (IntermediateField.restrict hKE)) M'.closure
        (algebraMap (IntermediateField.restrict hKE)
          (v'.adicCompletion (IntermediateField.restrict hKE))
          (IntermediateField.restrictAlgEquiv hKE x)) := by
  exact G2CoxeterLocalModelR29.compatible_base E' (IntermediateField.restrict hKE)
    M' hEQ j' hj' (IntermediateField.restrictAlgEquiv hKE x)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "K0" => cyclotomicField 3

def sourceFieldCase (m : ℕ) : LocalGlobalSourceAmbient.FieldCase m K0 :=
  Or.inr (Or.inr ⟨3, by decide, rfl⟩)

def sourceFieldInClosure : K0 ≤ cyclotomicClosure :=
  cyclotomicField_le_closure (by decide)

variable (alpha : cyclotomicClosureˣ)

def finiteAmbient := LocalGlobalSourceAmbient.ambient (Ambient phi) K0
  sourceFieldInClosure (alpha : cyclotomicClosure)
  (Nat.card (Ambient phi ⧸ normal phi)) Nat.card_pos
  (LocalGlobalSemidirectTheorem.quotientFieldCase phi K0 (sourceFieldCase (orderOf phi)))

abbrev coefficientField : IntermediateField ℚ ℂ := (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field
abbrev baseField : IntermediateField ℚ (coefficientField (sigma := sigma) (hr := hr) alpha) :=
  IntermediateField.restrict (finiteAmbient (sigma := sigma) (hr := hr) alpha).base_le
abbrev Places := HeightOneSpectrum (𝓞 (baseField (sigma := sigma) (hr := hr) alpha))

local notation "E" => coefficientField (sigma := sigma) (hr := hr) alpha
local notation "Base" => baseField (sigma := sigma) (hr := hr) alpha

def baseEquiv : K0 ≃ₐ[ℚ] Base :=
  IntermediateField.restrictAlgEquiv (finiteAmbient (sigma := sigma) (hr := hr) alpha).base_le

local instance completionCharZero (v : Places (sigma := sigma) (hr := hr) alpha) :
    CharZero (v.adicCompletion Base) :=
  charZero_of_injective_ringHom (algebraMap Base (v.adicCompletion Base)).injective

def localBaseEmbedding (v : Places (sigma := sigma) (hr := hr) alpha) :
    K0 →ₐ[ℚ] v.adicCompletion Base :=
  ((algebraMap Base (v.adicCompletion Base)).toRatAlgHom).comp
    (baseEquiv (sigma := sigma) (hr := hr) alpha).toAlgHom

variable {v : Places (sigma := sigma) (hr := hr) alpha}
  (M : CyclotomicLocalKummer.LocalModel (baseField (sigma := sigma) (hr := hr) alpha) (coefficientField (sigma := sigma) (hr := hr) alpha) v)

local instance closureCharZero : CharZero M.closure :=
  charZero_of_injective_ringHom M.coefficientEmbedding.injective

variable (j : cyclotomicClosure →ₐ[ℚ] M.closure)
  (hj : ∀ x : (coefficientField (sigma := sigma) (hr := hr) alpha),
    j (IntermediateField.inclusion (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
      M.coefficientEmbedding x)

include hj in
theorem original_base_compatibility (x : K0) :
    j (IntermediateField.inclusion sourceFieldInClosure x) =
      algebraMap (v.adicCompletion Base) M.closure
        (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v x) := by
  exact restricted_base_compatibility E K0
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).base_le
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure M j hj x

variable (xi : K0ˣ)
  (halpha : (((alpha : cyclotomicClosure) : ℂ) ^ (2 * f)) =
    (((xi : K0) : ℂ) ^ (f + 1)))

include hj halpha in
theorem original_local_root_power :
    Units.map j.toMonoidHom alpha ^ (2 * f) =
      Units.map (algebraMap (v.adicCompletion Base) M.closure).toMonoidHom
        ((Units.map (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi) ^ (f + 1)) := by
  have ha : (alpha : cyclotomicClosure) ^ (2 * f) =
      IntermediateField.inclusion sourceFieldInClosure ((xi : K0) ^ (f + 1)) := by
    apply Subtype.ext
    exact halpha
  apply Units.ext
  change j (alpha : cyclotomicClosure) ^ (2 * f) =
    algebraMap (v.adicCompletion Base) M.closure
      ((localBaseEmbedding (sigma := sigma) (hr := hr) alpha v (xi : K0)) ^ (f + 1))
  rw [← map_pow, ha, original_base_compatibility alpha M j hj]
  rw [map_pow]

variable (chi : Irr (fixed sigma (2 * f)))
  (horder : orderOf (automorphism sigma (2 * f) hr) = 2 * f)

include hj halpha horder in
theorem local_condition
    (C : Cohomology D (v.adicCompletion Base))
    (htrace : G2CoxeterLocalUpperR29.TraceRecognition D C.pullback
      (Units.map (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi) j chi)
    (hvirtual : CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) M.closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    M.LocalReturns
      (fun Y : CharacterExtensions (normal phi) (normalCharacter phi chi) =>
        LocalGlobalFiniteCharacterReturns.value E Y.val
          ((finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.character_field_le Y.val))
      (LocalGlobalFiniteCharacterReturns.unit E alpha
        (finiteAmbient (sigma := sigma) (hr := hr) alpha).parameter_mem : E)
      (CyclicKummerCharacterEquations.exponent (normal phi) (generator phi) (generator_spans phi)) := by
  exact G2CoxeterLocalModelR29.original_localReturns E Base M
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure j hj
    alpha (finiteAmbient (sigma := sigma) (hr := hr) alpha).parameter_mem D C.pullback
    (Units.map (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi)
    (G2CoxeterOriginalNormalizationRootR29.localRoot (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v))
    (G2CoxeterOriginalNormalizationRootR29.localRoot_square _) 
    (original_local_root_power alpha M j hj xi halpha) horder chi htrace
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.character_field_le
    hvirtual hA hN hQ

variable
  (models : ∀ v : Places (sigma := sigma) (hr := hr) alpha,
    CyclotomicLocalKummer.LocalModel (baseField (sigma := sigma) (hr := hr) alpha) (coefficientField (sigma := sigma) (hr := hr) alpha) v)
  (cohomology : ∀ v : Places (sigma := sigma) (hr := hr) alpha,
    ¬v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) → Cohomology D (v.adicCompletion (baseField (sigma := sigma) (hr := hr) alpha)))

/-- The published original trace identity, for the fixed genuine local
cohomology and every embedding compatible with the prescribed entire E.
This is the exact source boundary, not a character return hypothesis. -/
def TraceInput : Prop :=
  ∀ (v : Places (sigma := sigma) (hr := hr) alpha)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}))
    (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
    (∀ x : E, j (IntermediateField.inclusion
      (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
    G2CoxeterLocalUpperR29.TraceRecognition D (cohomology v hv).pullback
      (Units.map (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v).toMonoidHom xi) j chi

include halpha horder in
/-- The original local condition at a place away from three, with its
embedding chosen on the entire prescribed finite coefficient field. -/
theorem local_condition_of_trace
    (htrace : TraceInput D alpha xi chi models cohomology)
    (hvirtual : ∀ (v : Places (sigma := sigma) (hr := hr) alpha)
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) (models v).closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi))
    (v : Places (sigma := sigma) (hr := hr) alpha)
    (hv : ¬v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})) :
    LocalGlobalSemidirectTheorem.LocalCondition phi chi K0 sourceFieldInClosure alpha
      (sourceFieldCase (orderOf phi)) models v := by
  classical
  obtain ⟨j, hj⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base (models v)
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure
  exact local_condition D alpha (models v) j hj xi halpha chi horder (cohomology v hv)
    (htrace v hv j hj) (hvirtual v j) hA hN hQ

include halpha horder in
/-- Original character invariance follows from one of the genuine local
cohomology models; it is not an independent source premise. -/
theorem original_invariant_of_trace
    (htrace : TraceInput D alpha xi chi models cohomology) :
    ∀ g : S, chi (phi g) = chi g := by
  classical
  obtain ⟨v2, hv2, hv3⟩ := NumberFieldTwoThreePlacesR29.exists_dyadic_not_three Base
  obtain ⟨j2, hj2⟩ := G2CoxeterLocalModelR29.exists_coefficient_embedding E Base (models v2)
    (finiteAmbient (sigma := sigma) (hr := hr) alpha).toAmbient.field_le_closure
  have hinv : ∀ g : S, chi (phi g) = chi g :=
    G2CoxeterLocalUpperR29.original_invariant D (cohomology v2 hv3).pullback
      (Units.map (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v2).toMonoidHom xi)
      (G2CoxeterOriginalNormalizationRootR29.localRoot (localBaseEmbedding (sigma := sigma) (hr := hr) alpha v2))
      (G2CoxeterOriginalNormalizationRootR29.localRoot_square _) j2 alpha
      (original_local_root_power alpha (models v2) j2 hj2 xi halpha) horder chi (htrace v2 hv3 j2 hj2)
  exact hinv

include halpha horder in
theorem original_root_power_mem :
    ((alpha : cyclotomicClosure) ^ orderOf phi : ℂ) ∈ K0 := by
  rw [horder]
  change (((alpha : cyclotomicClosure) : ℂ) ^ (2 * f)) ∈ K0
  rw [halpha]
  exact (cyclotomicField 3).pow_mem (xi : K0).property (f + 1)

include halpha horder in
/-- The original all-element global extension and common quotient response.
Geck's original character field inclusion is retained as its own cited input. -/
theorem exists_returns
    (hchi : chi.field ≤ K0)
    (htrace : TraceInput D alpha xi chi models cohomology)
    (hvirtual : ∀ (v : Places (sigma := sigma) (hr := hr) alpha)
      (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      CyclotomicVirtualTraceComparisonInputR29.Input (Ambient phi) (models v).closure j)
    (hA : BrauerRealisationInput (Ambient phi))
    (hN : BrauerRealisationInput (normal phi))
    (hQ : BrauerRealisationInput (Ambient phi ⧸ normal phi)) :
    ∃ Z : Irr (Ambient phi),
      (∀ g : S, Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict sourceFieldInClosure).fixingSubgroup,
        ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
          Irr.galoisConjugate hA tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
          (ell (generator phi) : ℂ) =
            ((tau.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  have hlocal := local_condition_of_trace (D := D) (alpha := alpha) (xi := xi)
    (halpha := halpha) (chi := chi) (horder := horder) (models := models)
    (cohomology := cohomology) htrace hvirtual hA hN hQ
  have hinv := original_invariant_of_trace (D := D) (alpha := alpha) (xi := xi)
    (halpha := halpha) (chi := chi) (horder := horder) (models := models)
    (cohomology := cohomology) htrace
  have hpower := original_root_power_mem (sigma := sigma) (hr := hr)
    (alpha := alpha) (xi := xi) (halpha := halpha) (horder := horder)
  obtain ⟨v2, hv2, hv3⟩ := NumberFieldTwoThreePlacesR29.exists_dyadic_not_three Base
  let excluded := (NumberFieldTwoThreePlacesR29.places_above_three_finite Base).toFinset
  apply LocalGlobalSemidirectTheorem.exists_returns phi chi K0 sourceFieldInClosure hchi
    alpha hpower (sourceFieldCase (orderOf phi)) hA hinv excluded models
  · intro v hv
    apply hlocal v
    intro hv3
    apply hv
    exact (NumberFieldTwoThreePlacesR29.places_above_three_finite Base).mem_toFinset.mpr hv3
  · exact Or.inr ⟨v2, hv2, hlocal v2 hv3⟩

end Feit.G2CoxeterOriginalGlobalUpperR29
