import Feit.ArbitrarySelectorCoverR33
import Feit.MatchedPairJointCharactersR33

/-! Arbitrary-N isotypic restriction on the original projector range.
The lower action, original intersection character and common coefficient
return use retained generic results. The output keeps the actual finite
cover, original N/M, same upper/lower representations and full X/Y. -/

noncomputable section
set_option Elab.async false
namespace Feit.ArbitrarySelectorCoverR33

open SelectorStabilizerGeometryR2 SelectorCyclotomicReturnsR2

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n) (U : Subgroup N) (η : Irr U)

def lowerRepresentation : Representation ℂ (lower χ R hχ U η) (SourceSelectorCoverR2.selectorSpace R U η) :=
  IsotypicSubspaceTransportR2.actionRepresentation R U η
    ((representation χ R hχ).comp (lower χ R hχ U η).subtype)
    (lowerSubgroupAction χ R hχ U η) (lowerSubgroupAction_eta χ R hχ U η)
    (fun g u => representation_intertwines χ R hχ g.val u)

@[simp] theorem lowerRepresentation_apply_val (g : lower χ R hχ U η)
    (v : SourceSelectorCoverR2.selectorSpace R U η) :
    (lowerRepresentation χ R hχ U η g v : V) = representation χ R hχ g.val v := rfl

def stabilizerEmbedding : IsotypicStabilizerTraceR2.stabilizer U η →* lower χ R hχ U η :=
  ((embedding χ R hχ).comp (IsotypicStabilizerTraceR2.inclusion U η)).codRestrict
    (lower χ R hχ U η) (fun y =>
      (embedding_mem_lower χ R hχ U η _).mpr ⟨y, rfl⟩)

@[simp] theorem stabilizerEmbedding_val (y : IsotypicStabilizerTraceR2.stabilizer U η) :
    (stabilizerEmbedding χ R hχ U η y : Cover χ R hχ) =
      embedding χ R hχ (IsotypicStabilizerTraceR2.inclusion U η y) := rfl

theorem lowerRepresentation_comp_stabilizer :
    (lowerRepresentation χ R hχ U η).comp (stabilizerEmbedding χ R hχ U η) =
      IsotypicStabilizerTraceR2.representation R U η := by
  apply MonoidHom.ext
  intro y
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change representation χ R hχ (embedding χ R hχ _) v = R _ v
  rw [representation_embedding]

theorem lowerRepresentation_irreducible
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    Representation.IsIrreducible (lowerRepresentation χ R hχ U η) := by
  let : Representation.IsIrreducible (IsotypicStabilizerTraceR2.representation R U η) :=
    SourceSelectorCoverR2.stabilizerRepresentation_irreducible R U η hmult
  let : Representation.IsIrreducible
      ((lowerRepresentation χ R hχ U η).comp (stabilizerEmbedding χ R hχ U η)) := by
    rw [lowerRepresentation_comp_stabilizer]
    infer_instance
  exact WreathTensor.irreducible_of_comp _ (stabilizerEmbedding χ R hχ U η)

def originalLowerEmbedding : originalLower U η →* lower χ R hχ U η :=
  ((embedding χ R hχ).comp (originalLower U η).subtype).codRestrict
    (lower χ R hχ U η) (fun m => (embedding_mem_lower χ R hχ U η m).mpr m.property)

theorem lowerRepresentation_comp_original :
    (lowerRepresentation χ R hχ U η).comp (originalLowerEmbedding χ R hχ U η) =
      SourceSelectorCoverR2.betaRepresentation R U η := by
  apply MonoidHom.ext
  intro m
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [SourceSelectorCoverR2.betaRepresentation_apply_val]
  change representation χ R hχ (embedding χ R hχ m.val) v = _
  rw [representation_embedding]

theorem lowerRepresentation_centralizer
    (c : Subgroup.centralizer (normal χ R hχ : Set (Cover χ R hχ))) :
    lowerRepresentation χ R hχ U η ⟨c.val, centralizer_le_lower χ R hχ U η c.property⟩ =
      (centralizerCharacter χ R hχ c : ℂ) • (1 : Module.End ℂ (SourceSelectorCoverR2.selectorSpace R U η)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change representation χ R hχ c.val v = (centralizerCharacter χ R hχ c : ℂ) • (v : V)
  rw [representation_centralizer]
  rfl

theorem lowerRepresentation_original_character
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : originalLower U η) :
    (lowerRepresentation χ R hχ U η).character (originalLowerEmbedding χ R hχ U η m) =
      SourceSelectorCoverR2.beta R U η hmult m := by
  rw [SourceSelectorCoverR2.beta_apply]
  exact congrFun (congrArg Representation.character
    (lowerRepresentation_comp_original χ R hχ U η)) m

def normalEquiv : N ≃* normal χ R hχ :=
  (baseNormalEquiv χ).trans
    (CentralCocycleExtension.normalEquiv (baseNormal χ) (cocycle χ R hχ))

@[simp] theorem normalEquiv_val (n : N) :
    (normalEquiv χ R hχ n : Cover χ R hχ) = embedding χ R hχ n := rfl

def intersectionEquiv : originalLower U η ≃*
    (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ)) :=
  ((originalLower U η).equivMapOfInjective (embedding χ R hχ) (embedding_injective χ R hχ)).trans
    (MulEquiv.subgroupCongr (normal_inf_lower χ R hχ U η).symm)

@[simp] theorem intersectionEquiv_val (m : originalLower U η) :
    (intersectionEquiv χ R hχ U η m : Cover χ R hχ) = embedding χ R hχ m.val := rfl

def normalCharacter : OrdinaryIrreducibleCharacter (normal χ R hχ) :=
  χ.realization.pullbackOfEquiv (normalEquiv χ R hχ).symm

@[simp] theorem normalCharacter_apply (n : normal χ R hχ) :
    (normalCharacter χ R hχ).character n = χ ((normalEquiv χ R hχ).symm n) :=
  congrFun χ.realization_character _

@[simp] theorem normalCharacter_field : (normalCharacter χ R hχ).field = χ.field :=
  (χ.realization.pullback_field _ (normalEquiv χ R hχ).symm.surjective).trans χ.realization_field

def intersectionCharacter
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    OrdinaryIrreducibleCharacter (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ)) :=
  (SourceSelectorCoverR2.beta R U η hmult).realization.pullbackOfEquiv (intersectionEquiv χ R hχ U η).symm

@[simp] theorem intersectionCharacter_apply
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ))) :
    (intersectionCharacter χ R hχ U η hmult).character m =
      SourceSelectorCoverR2.beta R U η hmult ((intersectionEquiv χ R hχ U η).symm m) :=
  congrFun (SourceSelectorCoverR2.beta R U η hmult).realization_character _

@[simp] theorem intersectionCharacter_field
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    (intersectionCharacter χ R hχ U η hmult).field = (SourceSelectorCoverR2.beta R U η hmult).field :=
  ((SourceSelectorCoverR2.beta R U η hmult).realization.pullback_field _
    (intersectionEquiv χ R hχ U η).symm.surjective).trans (SourceSelectorCoverR2.beta R U η hmult).realization_field

theorem upper_affords_normal (n : normal χ R hχ) :
    (representation χ R hχ).character n.val = (normalCharacter χ R hχ).character n := by
  obtain ⟨m, rfl⟩ := (normalEquiv χ R hχ).surjective n
  rw [normalCharacter_apply, MulEquiv.symm_apply_apply]
  change LinearMap.trace ℂ V (representation χ R hχ (embedding χ R hχ m)) = χ m
  rw [representation_embedding]
  exact hχ m

theorem lower_affords_intersection
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ))) :
    (lowerRepresentation χ R hχ U η).character ⟨m.val, m.property.2⟩ =
      (intersectionCharacter χ R hχ U η hmult).character m := by
  obtain ⟨n, rfl⟩ := (intersectionEquiv χ R hχ U η).surjective m
  rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply]
  exact lowerRepresentation_original_character χ R hχ U η hmult n

theorem geometry
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤) :
    MatchedPairGeometry (normal χ R hχ) (lower χ R hχ U η) := {
  normal := inferInstance
  centralizer_le := centralizer_le_lower χ R hχ U η
  factor x := by
    have hx : x ∈ normal χ R hχ ⊔ lower χ R hχ U η := by
      rw [normal_sup_lower χ R hχ U η hproduct]
      trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := intersection_proper χ R hχ U η hproper }

theorem transported_action_image :
    (conjugationImage (normal χ R hχ)).map
      (MulAut.congr (normalEquiv χ R hχ).symm).toMonoidHom = automorphisms χ := by
  rw [conjugationImage_map_congr (normal χ R hχ) (normalEquiv χ R hχ).symm
    (action χ R hχ) ?_]
  · exact action_range χ R hχ
  · intro g n
    obtain ⟨m, rfl⟩ := (normalEquiv χ R hχ).surjective n
    rw [MulEquiv.symm_apply_apply]
    apply (normalEquiv χ R hχ).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    exact conjugation_embedding χ R hχ g m

theorem source_field_inclusion
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hfield : χ.field ≤ (SourceSelectorCoverR2.beta R U η hmult).field) :
    (normalCharacter χ R hχ).field ≤ (intersectionCharacter χ R hχ U η hmult).field := by
  simpa only [normalCharacter_field, intersectionCharacter_field] using hfield

theorem normal_restriction_field :
    characterField (Representation.character
      ((representation χ R hχ).comp (normal χ R hχ).subtype)) =
      χ.field := by
  calc
    _ = (normalCharacter χ R hχ).field :=
      congrArg characterField (funext (upper_affords_normal χ R hχ))
    _ = χ.field := normalCharacter_field χ R hχ

/-- All clauses of the matched pair, on the exact constructed cover and
actual intersection character. In particular the coefficient-return clause
is proved, not supplied as data. -/
def matchedPair
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (SourceSelectorCoverR2.beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    CyclotomicMatchedPairData (normal χ R hχ) (lower χ R hχ U η)
      (normalCharacter χ R hχ) (conjugationImage (normal χ R hχ)) := by
  letI := lowerRepresentation_irreducible χ R hχ U η hmult
  let geo := geometry χ R hχ U η hproduct hproper
  let μ := LinearCharacterGalois.closure (centralizerCharacter χ R hχ)
  refine cyclotomicMatchedPairOfRepresentations (normal χ R hχ) (lower χ R hχ U η)
    (normalCharacter χ R hχ) (intersectionCharacter χ R hχ U η hmult) geo
    (model (representation χ R hχ) hΩ) (model (lowerRepresentation χ R hχ U η) hH)
    ?_ ?_ μ ?_ ?_ ?_
  · intro n
    rw [model_character]
    exact upper_affords_normal χ R hχ n
  · intro m
    rw [model_character]
    exact lower_affords_intersection χ R hχ U η hmult m
  · intro c v
    have he := model_scalar (representation χ R hχ) hΩ c.val (μ c) (by
      simpa only [μ, LinearCharacterGalois.closure_coe] using
        representation_centralizer χ R hχ c)
    rw [he]
    rfl
  · intro c v
    have he := model_scalar (lowerRepresentation χ R hχ U η) hH
      ⟨c.val, geo.centralizer_le c.property⟩ (μ c) (by
        simpa only [μ, LinearCharacterGalois.closure_coe] using
          lowerRepresentation_centralizer χ R hχ U η c)
    rw [he]
    rfl
  · intro σ hσ
    let : Representation.IsIrreducible
        (IsotypicSubspaceTransportR2.actionRepresentation R U η
          ((representation χ R hχ).comp (lower χ R hχ U η).subtype)
          (lowerSubgroupAction χ R hχ U η) (lowerSubgroupAction_eta χ R hχ U η)
          (fun g u => representation_intertwines χ R hχ g.val u)) :=
      lowerRepresentation_irreducible χ R hχ U η hmult
    exact common_return R U η (embedding χ R hχ) (normal χ R hχ)
      (lower χ R hχ U η) (fun n => by rw [normal_eq_range]; exact ⟨n, rfl⟩)
      (representation χ R hχ) (representation_embedding χ R hχ)
      (lowerSubgroupAction χ R hχ U η) (lowerSubgroupAction_eta χ R hχ U η)
      (fun g u => representation_intertwines χ R hχ g.val u) hΩ hH
      ((SourceSelectorCoverR2.beta R U η hmult).field)
      (by rw [normal_restriction_field]; exact hfield)
      (SourceSelectorCoverR2.beta_field_bounds R U η hmult).1 σ
      (by simpa only [intersectionCharacter_field] using hσ)

@[simp] theorem matchedPair_alpha
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (SourceSelectorCoverR2.beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    (matchedPair χ R hχ U η hmult hproduct hproper hfield hΩ hH).alpha =
      intersectionCharacter χ R hχ U η hmult := rfl

/-- Exact concrete output: the original projector action and the same pair
afford the full characters and their common coefficient returns. -/
structure IsotypicWitness
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) where
  pair : CyclotomicMatchedPairData (normal χ R hχ) (lower χ R hχ U η)
    (normalCharacter χ R hχ) (conjugationImage (normal χ R hχ))
  alpha_original : ∀ m : originalLower U η,
    pair.alpha.character (intersectionEquiv χ R hχ U η m) =
      SourceSelectorCoverR2.beta R U η hmult m
  upper_original : ∀ g : Cover χ R hχ,
    (pair.upper.character g : ℂ) = (representation χ R hχ).character g
  lower_original : ∀ h : lower χ R hχ U η,
    (pair.lower.character h : ℂ) = (lowerRepresentation χ R hχ U η).character h
  upper_equivalence : Representation.Equiv (representation χ R hχ)
    (coordinateScalarExtension cyclotomicClosure.subtype pair.upper)
  lower_equivalence : Representation.Equiv (lowerRepresentation χ R hχ U η)
    (coordinateScalarExtension cyclotomicClosure.subtype pair.lower)
  characters : MatchedPairJointCharactersR33.Witnesses pair hΩ hH
  action_image : (conjugationImage (normal χ R hχ)).map
    (MulAut.congr (normalEquiv χ R hχ).symm).toMonoidHom = automorphisms χ

/-- The original isotypic-restriction conclusion, without perfectness or
linearity of eta. The only cited inputs are the two precise Brauer models. -/
theorem exists_isotypic_witness
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (SourceSelectorCoverR2.beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R U η) ∧
      Nonempty (IsotypicWitness χ R hχ U η hmult hΩ hH) := by
  letI := lowerRepresentation_irreducible χ R hχ U η hmult
  let P := matchedPair χ R hχ U η hmult hproduct hproper hfield hΩ hH
  obtain ⟨J⟩ := MatchedPairJointCharactersR33.exists_witnesses P hΩ hH
  refine ⟨SourceSelectorCoverR2.betaRepresentation_irreducible R U η hmult, ⟨{
    pair := P
    alpha_original := ?_
    upper_original := ?_
    lower_original := ?_
    upper_equivalence := modelEquiv (representation χ R hχ) hΩ
    lower_equivalence := modelEquiv (lowerRepresentation χ R hχ U η) hH
    characters := J
    action_image := transported_action_image χ R hχ
  }⟩⟩
  · intro m
    change (intersectionCharacter χ R hχ U η hmult).character
      (intersectionEquiv χ R hχ U η m) = _
    rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply]
  · intro g
    exact model_character (representation χ R hχ) hΩ g
  · intro h
    exact model_character (lowerRepresentation χ R hχ U η) hH h

end Feit.ArbitrarySelectorCoverR33
