import Feit.SelectorMatchedCharactersR2
import Feit.SelectorCyclotomicReturnsR2
import Feit.ComponentSourceCondition

/-! The literal multiplicity-one selector construction. The finite cover,
the exact original normalizer M, the representation on the actual isotypic
subspace, and every common coefficient return are constructed. The only
published inputs are Brauer realization for the two constructed finite
groups. The two coefficient models are fixed before the coefficient
automorphism is quantified. -/

noncomputable section
namespace Feit.SourceSelectorCoverR2

open SelectorStabilizerGeometryR2 SelectorCyclotomicReturnsR2

set_option maxHeartbeats 1000000

variable {N V : Type} [Group N] [Finite N] [Group.IsPerfect N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n) (U : Subgroup N) (η : Irr U)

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
    (hfield : χ.field ≤ (beta R U η hmult).field)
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
      ((beta R U η hmult).field)
      (by rw [normal_restriction_field]; exact hfield)
      (beta_field_bounds R U η hmult).1 σ
      (by simpa only [intersectionCharacter_field] using hσ)

@[simp] theorem matchedPair_alpha
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    (matchedPair χ R hχ U η hmult hproduct hproper hfield hΩ hH).alpha =
      intersectionCharacter χ R hχ U η hmult := rfl

/-- A matched-pair realization of the original abstract N and χ, with the
whole original automorphism stabilizer as action image. -/
def selectorRealization
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    CyclotomicMatchedPairRealization N χ.realization (automorphisms χ) where
  ambient := Cover χ R hχ
  normal := normal χ R hχ
  lower := lower χ R hχ U η
  normalEquiv := (normalEquiv χ R hχ).symm
  actionGroup := conjugationImage (normal χ R hχ)
  pair := matchedPair χ R hχ U η hmult hproduct hproper hfield hΩ hH
  action_image := transported_action_image χ R hχ

/-- The source selector conclusion retains the same original M and β,
not just an unspecified proper subgroup or an unrelated lower character. -/
theorem source_selector
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤)
    (hfield : χ.field ≤ (beta R U η hmult).field)
    (hΩ : BrauerRealisationInput (Cover χ R hχ))
    (hH : BrauerRealisationInput (lower χ R hχ U η)) :
    Representation.IsIrreducible (betaRepresentation R U η) ∧
      ∃ P : CyclotomicMatchedPairRealization N χ.realization (automorphisms χ),
        ∃ e : originalLower U η ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
          (∀ m, P.pair.alpha.character (e m) = beta R U η hmult m) := by
  refine ⟨betaRepresentation_irreducible R U η hmult,
    selectorRealization χ R hχ U η hmult hproduct hproper hfield hΩ hH,
    intersectionEquiv χ R hχ U η, ?_, ?_⟩
  · intro m
    change (normalEquiv χ R hχ).symm ((normalEquiv χ R hχ) m.val) = m.val
    exact MulEquiv.symm_apply_apply _ _
  · intro m
    change (intersectionCharacter χ R hχ U η hmult).character
      (intersectionEquiv χ R hχ U η m) = _
    rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply]

end Feit.SourceSelectorCoverR2
