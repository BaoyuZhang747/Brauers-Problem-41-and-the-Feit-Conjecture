import Feit.ArbitrarySelectorMatchedR33
import Feit.GradedSelectorCharacterR2

/-! The current arbitrary-finite-group isotypic-space relation on the SAME
linear-character projector image. Retained R2 trace/multiplicity/field proofs
are reused unchanged. Only the old perfect-group cover is replaced by the
already constructed arbitrary-N R33 cover, keeping original U, theta and R.
No theta multiplicity-one premise or normalizer enlargement is introduced. -/

noncomputable section
namespace Feit.ArbitraryGradedSelectorR52

open SelectorStabilizerGeometryR2 ArbitrarySelectorCoverR33 SelectorCyclotomicReturnsR2

set_option Elab.async false

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n) (U : Subgroup N) (θ : Irr U)
  [Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R U θ)]

theorem lower_irreducible :
    Representation.IsIrreducible (lowerRepresentation χ R hχ U θ) := by
  let : Representation.IsIrreducible
      ((lowerRepresentation χ R hχ U θ).comp (originalLowerEmbedding χ R hχ U θ)) := by
    rw [lowerRepresentation_comp_original]
    infer_instance
  exact WreathTensor.irreducible_of_comp _ (originalLowerEmbedding χ R hχ U θ)

def intersectionCharacter : OrdinaryIrreducibleCharacter
    (normal χ R hχ ⊓ lower χ R hχ U θ : Subgroup (Cover χ R hχ)) :=
  (GradedSelectorCharacterR2.beta R U θ).realization.pullbackOfEquiv
    (intersectionEquiv χ R hχ U θ).symm

@[simp] theorem intersectionCharacter_apply
    (m : (normal χ R hχ ⊓ lower χ R hχ U θ : Subgroup (Cover χ R hχ))) :
    (intersectionCharacter χ R hχ U θ).character m =
      GradedSelectorCharacterR2.beta R U θ ((intersectionEquiv χ R hχ U θ).symm m) :=
  congrFun (GradedSelectorCharacterR2.beta R U θ).realization_character _

@[simp] theorem intersectionCharacter_field :
    (intersectionCharacter χ R hχ U θ).field = (GradedSelectorCharacterR2.beta R U θ).field :=
  ((GradedSelectorCharacterR2.beta R U θ).realization.pullback_field _
    (intersectionEquiv χ R hχ U θ).symm.surjective).trans
      (GradedSelectorCharacterR2.beta R U θ).realization_field

theorem lower_affords_intersection
    (m : (normal χ R hχ ⊓ lower χ R hχ U θ : Subgroup (Cover χ R hχ))) :
    (lowerRepresentation χ R hχ U θ).character ⟨m.val, m.property.2⟩ =
      (intersectionCharacter χ R hχ U θ).character m := by
  obtain ⟨n, rfl⟩ := (intersectionEquiv χ R hχ U θ).surjective m
  rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply,
    GradedSelectorCharacterR2.beta_apply]
  exact congrFun (congrArg Representation.character
    (lowerRepresentation_comp_original χ R hχ U θ)) n

/-- Actual graded-isotypic irreducibility replaces the ordinary selector's
multiplicity-one premise; the source field hypotheses give all returns. -/
def matchedPair
    (hdegree : θ.degree = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U θ))
    (hproper : originalLower U θ < ⊤)
    (hfield : χ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U θ)) :
    CyclotomicMatchedPairData (normal χ R hχ) (lower χ R hχ U θ)
      (normalCharacter χ R hχ) (conjugationImage (normal χ R hχ)) := by
  letI := lower_irreducible χ R hχ U θ
  let geo := geometry χ R hχ U θ hproduct hproper
  let μ := LinearCharacterGalois.closure (centralizerCharacter χ R hχ)
  refine cyclotomicMatchedPairOfRepresentations (normal χ R hχ) (lower χ R hχ U θ)
    (normalCharacter χ R hχ) (intersectionCharacter χ R hχ U θ) geo
    (model (representation χ R hχ) hΩ) (model (lowerRepresentation χ R hχ U θ) hH)
    ?_ ?_ μ ?_ ?_ ?_
  · intro n
    rw [model_character]
    exact upper_affords_normal χ R hχ n
  · intro m
    rw [model_character]
    exact lower_affords_intersection χ R hχ U θ m
  · intro c v
    have he := model_scalar (representation χ R hχ) hΩ c.val (μ c) (by
      simpa only [μ, LinearCharacterGalois.closure_coe] using
        representation_centralizer χ R hχ c)
    rw [he]
    rfl
  · intro c v
    have he := model_scalar (lowerRepresentation χ R hχ U θ) hH
      ⟨c.val, geo.centralizer_le c.property⟩ (μ c) (by
        simpa only [μ, LinearCharacterGalois.closure_coe] using
          lowerRepresentation_centralizer χ R hχ U θ c)
    rw [he]
    rfl
  · intro σ hσ
    let : Representation.IsIrreducible
        (IsotypicSubspaceTransportR2.actionRepresentation R U θ
          ((representation χ R hχ).comp (lower χ R hχ U θ).subtype)
          (lowerSubgroupAction χ R hχ U θ) (lowerSubgroupAction_eta χ R hχ U θ)
          (fun g u => representation_intertwines χ R hχ g.val u)) :=
      lower_irreducible χ R hχ U θ
    exact common_return R U θ (embedding χ R hχ) (normal χ R hχ)
      (lower χ R hχ U θ) (fun n => by rw [normal_eq_range]; exact ⟨n, rfl⟩)
      (representation χ R hχ) (representation_embedding χ R hχ)
      (lowerSubgroupAction χ R hχ U θ) (lowerSubgroupAction_eta χ R hχ U θ)
      (fun g u => representation_intertwines χ R hχ g.val u) hΩ hH
      ((GradedSelectorCharacterR2.beta R U θ).field)
      (by rw [normal_restriction_field]; exact hfield)
      (GradedSelectorCharacterR2.beta_field_bounds R U θ hdegree).1 σ
      (by simpa only [intersectionCharacter_field] using hσ)

def selectorRealization
    (hdegree : θ.degree = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U θ))
    (hproper : originalLower U θ < ⊤)
    (hfield : χ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U θ)) :
    CyclotomicMatchedPairRealization N χ.realization (automorphisms χ) where
  ambient := Cover χ R hχ
  normal := normal χ R hχ
  lower := lower χ R hχ U θ
  normalEquiv := (normalEquiv χ R hχ).symm
  actionGroup := conjugationImage (normal χ R hχ)
  pair := matchedPair χ R hχ U θ hdegree hproduct hproper hfield hΩ hH
  action_image := transported_action_image χ R hχ

theorem matched_selector
    (hdegree : θ.degree = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U θ))
    (hproper : originalLower U θ < ⊤)
    (hfield : χ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U θ)) :
    ∃ P : CyclotomicMatchedPairRealization N χ.realization (automorphisms χ),
      ∃ e : originalLower U θ ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, P.pair.alpha.character (e m) = GradedSelectorCharacterR2.beta R U θ m) := by
  refine ⟨selectorRealization χ R hχ U θ hdegree hproduct hproper hfield hΩ hH,
    intersectionEquiv χ R hχ U θ, ?_, ?_⟩
  · intro m
    change (normalEquiv χ R hχ).symm ((normalEquiv χ R hχ) m.val) = m.val
    exact MulEquiv.symm_apply_apply _ _
  · intro m
    change (intersectionCharacter χ R hχ U θ).character
      (intersectionEquiv χ R hχ U θ m) = _
    rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply]

local instance : Fintype U := Fintype.ofFinite U

/-- All conclusions of the source graded selector for the original chi,
original stabilizer, and its actual isotypic character beta. -/
theorem source_graded_selector
    (hdegree : θ.degree = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U θ))
    (hproper : originalLower U θ < ⊤)
    (hfield : χ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U θ)) :
    characterInnerProduct (GradedSelectorCharacterR2.beta R U θ : originalLower U θ → ℂ)
        (fun m => χ m.val) = 1 ∧
      (∀ m : originalLower U θ, GradedSelectorCharacterR2.beta R U θ m =
        (Nat.card U : ℂ)⁻¹ * ∑ u : U, θ u⁻¹ * χ (m.val * u)) ∧
      (θ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field ∧
        (GradedSelectorCharacterR2.beta R U θ).field ≤ χ.field ⊔ θ.field) ∧
      ∃ P : CyclotomicMatchedPairRealization N χ.realization (automorphisms χ),
        ∃ e : originalLower U θ ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (e m) = GradedSelectorCharacterR2.beta R U θ m) := by
  refine ⟨?_, ?_, ?_, matched_selector χ R hχ U θ hdegree hproduct hproper hfield hΩ hH⟩
  · have he : R.character ∘ (originalLower U θ).subtype = (fun m => χ m.val) :=
      funext (fun m => hχ m.val)
    have hm := GradedSelectorCharacterR2.multiplicity_one R U θ
    rw [he] at hm
    exact hm
  · intro m
    simpa only [hχ] using GradedSelectorCharacterR2.character_formula R U θ hdegree m
  · have hf : characterField R.character = χ.field := congrArg characterField (funext hχ)
    simpa only [hf] using GradedSelectorCharacterR2.beta_field_bounds R U θ hdegree


include hχ in
/-- Parts (b) and (c) do not require the field inclusion used in part (a). -/
theorem character_conclusions (hdegree : θ.degree = 1) :
    characterInnerProduct (GradedSelectorCharacterR2.beta R U θ : originalLower U θ → ℂ)
        (fun m => χ m.val) = 1 ∧
      (∀ m : originalLower U θ, GradedSelectorCharacterR2.beta R U θ m =
        (Nat.card U : ℂ)⁻¹ * ∑ u : U, θ u⁻¹ * χ (m.val * u)) ∧
      (θ.field ≤ (GradedSelectorCharacterR2.beta R U θ).field ∧
        (GradedSelectorCharacterR2.beta R U θ).field ≤ χ.field ⊔ θ.field) := by
  refine ⟨?_, ?_, ?_⟩
  · have he : R.character ∘ (originalLower U θ).subtype = (fun m => χ m.val) :=
      funext (fun m => hχ m.val)
    have hm := GradedSelectorCharacterR2.multiplicity_one R U θ
    rw [he] at hm
    exact hm
  · intro m
    simpa only [hχ] using GradedSelectorCharacterR2.character_formula R U θ hdegree m
  · have hf : characterField R.character = χ.field := congrArg characterField (funext hχ)
    simpa only [hf] using GradedSelectorCharacterR2.beta_field_bounds R U θ hdegree

end Feit.ArbitraryGradedSelectorR52
