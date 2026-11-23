import Feit.CyclotomicMatchedPairs
import Feit.CharacterTransport
import Feit.MatchedRestriction
import Feit.OuterActions

/-!
# Restriction of the actual cyclotomic matched-pair bundle

This proves the restriction argument following round08 `red:source-condition`
(`parts/reduction.tex:277-282`). The normal and lower characters are transported
along actual group isomorphisms, preserving irreducibility and their value
fields. Both ordinary representations, the common scalar character and the
simultaneous coefficient returns are restricted by genuine homomorphisms.

The target action group is the actual conjugation image of the restricted upper
group. When that upper subgroup contains the original centralizer, the entire
scalar-character domain is unchanged under its natural inclusion. This theorem
transports an existing matched pair; it does not supply the manuscript's new
family witnesses or identify the cyclotomic closure by a maximal-abelian
universal property.
-/

noncomputable section
namespace Feit

variable {Ω : Type*} [Group Ω]

/-- The restricted lower normal subgroup is literally the same ambient
intersection, expressed as a group isomorphism. -/
def restrictedIntersectionEquiv (N H E : Subgroup Ω) (hNE : N ≤ E) :
    (N.subgroupOf E ⊓ H.subgroupOf E : Subgroup E) ≃* (N ⊓ H : Subgroup Ω) where
  toFun m := ⟨((m : E) : Ω), m.property.1, m.property.2⟩
  invFun m := ⟨⟨(m : Ω), hNE m.property.1⟩, m.property.1, m.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The natural inclusion on centralizers of the unchanged normal group. -/
def restrictedCentralizerInclusion (N E : Subgroup Ω) (hNE : N ≤ E) :
    Subgroup.centralizer (N.subgroupOf E : Set E) →*
      Subgroup.centralizer (N : Set Ω) where
  toFun d := ⟨((d : E) : Ω), by
    exact (matched_restriction_centralizer N E hNE).le d.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Containment of the old centralizer makes this inclusion surjective, so
the restricted scalar character still has the full original domain. -/
theorem restrictedCentralizerInclusion_surjective (N E : Subgroup Ω)
    (hNE : N ≤ E) (hDE : Subgroup.centralizer (N : Set Ω) ≤ E) :
    Function.Surjective (restrictedCentralizerInclusion N E hNE) := by
  intro d
  refine ⟨⟨⟨(d : Ω), hDE d.property⟩, ?_⟩, rfl⟩
  rw [matched_restriction_centralizer N E hNE]
  exact d.property

/-- The common quotient character is composed with the natural quotient map;
both original invertible matrices are retained unchanged. -/
def CyclotomicCommonReturn.restrict
    {N H : Subgroup Ω} [N.Normal] {r s : ℕ}
    {R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure)}
    {S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure)}
    {σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure}
    (P : CyclotomicCommonReturn N H R S σ) (E : Subgroup Ω) :
    CyclotomicCommonReturn (N.subgroupOf E) (H.subgroupOf E)
      (R.comp E.subtype) (S.comp (restrictedLowerInclusion H E)) σ where
  returnCharacter := P.returnCharacter.comp
    (QuotientGroup.map (N.subgroupOf E) N E.subtype le_rfl)
  upperConjugator := P.upperConjugator
  lowerConjugator := P.lowerConjugator
  upper_return e := P.upper_return (e : Ω)
  lower_return h := P.lower_return (restrictedLowerInclusion H E h)

namespace CyclotomicMatchedPairData

variable [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {theta : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}

/-- Under the canonical identification of the unchanged normal group, the
restricted conjugation is exactly the original matched-pair action. -/
theorem restriction_action_compatible (P : CyclotomicMatchedPairData N H theta A)
    (E : Subgroup Ω) (hNE : N ≤ E) (e : E) (n : N.subgroupOf E) :
    Subgroup.subgroupOfEquivOfLe hNE (conjugationAction (N.subgroupOf E) e n) =
      ((P.action (e : Ω) : A) : MulAut N) (Subgroup.subgroupOfEquivOfLe hNE n) := by
  apply Subtype.ext
  exact (P.action_conjugation (e : Ω) (Subgroup.subgroupOfEquivOfLe hNE n)).symm

/-- The canonical restricted action image is isomorphic to the actual image
of the original action restricted to `E`, by their equal kernels. -/
def restrictionActionImageEquiv (P : CyclotomicMatchedPairData N H theta A)
    (E : Subgroup Ω) (hNE : N ≤ E) :
    conjugationImage (N.subgroupOf E) ≃* (P.action.comp E.subtype).range := by
  have hker : (conjugationAction (N.subgroupOf E)).ker =
      (P.action.comp E.subtype).ker := by
    rw [conjugationAction_ker, ← MonoidHom.comap_ker, P.action_kernel]
    exact matched_restriction_centralizer N E hNE
  exact (QuotientGroup.quotientKerEquivRange (conjugationAction (N.subgroupOf E))).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivRange (P.action.comp E.subtype)))

/-- Taking the full inverse image of an action subgroup has exactly that
subgroup as its action image, using the original action's surjectivity. -/
theorem action_preimage_range (P : CyclotomicMatchedPairData N H theta A)
    (B : Subgroup A) :
    (P.action.comp (B.comap P.action).subtype).range = B := by
  ext a
  constructor
  · rintro ⟨e, rfl⟩
    exact e.property
  · intro ha
    obtain ⟨ω, hω⟩ := P.action_surjective a
    refine ⟨⟨ω, ?_⟩, hω⟩
    change P.action ω ∈ B
    rwa [hω]

/-- The full inverse image always contains the entire original centralizer. -/
theorem centralizer_le_action_preimage (P : CyclotomicMatchedPairData N H theta A)
    (B : Subgroup A) : Subgroup.centralizer (N : Set Ω) ≤ B.comap P.action := by
  intro d hd
  have hker : d ∈ P.action.ker := P.action_kernel.symm ▸ hd
  change P.action d ∈ B
  rw [show P.action d = 1 from hker]
  exact B.one_mem

/-- Containing the original inner actions ensures that the full inverse image
contains the normal group, as required for the restriction construction. -/
theorem normal_le_action_preimage (P : CyclotomicMatchedPairData N H theta A)
    (B : Subgroup A) (hinner : ∀ n : N, P.action (n : Ω) ∈ B) :
    N ≤ B.comap P.action := fun n hn => hinner ⟨n, hn⟩

/-- In the full inverse-image case the constructed action group is explicitly
isomorphic to the prescribed subgroup of the old action group. -/
def restrictionActionPreimageEquiv (P : CyclotomicMatchedPairData N H theta A)
    (B : Subgroup A) (hinner : ∀ n : N, P.action (n : Ω) ∈ B) :
    conjugationImage (N.subgroupOf (B.comap P.action)) ≃* B :=
  (P.restrictionActionImageEquiv (B.comap P.action)
    (P.normal_le_action_preimage B hinner)).trans
      (MulEquiv.subgroupCongr (P.action_preimage_range B))

/-- Restrict all four clauses of the existing cyclotomic matched pair to an
intermediate upper subgroup. The target is its actual conjugation image.
The hypothesis that `E` contains the old centralizer is only needed to identify
the scalar-character domain with the whole original centralizer, as proved by
`restrictedCentralizerInclusion_surjective`. -/
def restrict (P : CyclotomicMatchedPairData N H theta A)
    (E : Subgroup Ω) (hNE : N ≤ E) :
    CyclotomicMatchedPairData (N.subgroupOf E) (H.subgroupOf E)
      (theta.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe hNE))
      (conjugationImage (N.subgroupOf E)) where
  alpha := P.alpha.pullbackOfEquiv (restrictedIntersectionEquiv N H E hNE)
  geometry := P.geometry.restrict E hNE
  action := (conjugationAction (N.subgroupOf E)).rangeRestrict
  action_surjective := (conjugationAction (N.subgroupOf E)).rangeRestrict_surjective
  action_conjugation _ _ := rfl
  action_kernel := by
    rw [MonoidHom.ker_rangeRestrict]
    exact conjugationAction_ker (N.subgroupOf E)
  inner_mem n := ⟨(n : E), by
    change MulAut.conjNormal (n : E) = MulAut.conj n
    exact MulAut.conjNormal_val⟩
  theta_invariant := by
    intro a n
    obtain ⟨e, he⟩ := a.property
    change theta.character (Subgroup.subgroupOfEquivOfLe hNE ((a : MulAut (N.subgroupOf E)) n)) =
      theta.character (Subgroup.subgroupOfEquivOfLe hNE n)
    rw [← he, P.restriction_action_compatible E hNE]
    exact P.theta_invariant (P.action (e : Ω)) _
  upperDimension := P.upperDimension
  lowerDimension := P.lowerDimension
  upper := P.upper.comp E.subtype
  lower := P.lower.comp (restrictedLowerInclusion H E)
  upper_affords n := P.upper_affords (Subgroup.subgroupOfEquivOfLe hNE n)
  lower_affords m := P.lower_affords (restrictedIntersectionEquiv N H E hNE m)
  field_inclusion :=
    (theta.pullback_field (Subgroup.subgroupOfEquivOfLe hNE).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hNE).surjective).le.trans
      (P.field_inclusion.trans
        (P.alpha.pullback_field (restrictedIntersectionEquiv N H E hNE).toMonoidHom
          (restrictedIntersectionEquiv N H E hNE).surjective).ge)
  scalarCharacter := P.scalarCharacter.comp (restrictedCentralizerInclusion N E hNE)
  upper_scalar d v := P.upper_scalar (restrictedCentralizerInclusion N E hNE d) v
  lower_scalar d v := P.lower_scalar (restrictedCentralizerInclusion N E hNE d) v
  coefficient_returns := by
    intro σ hσ
    have hσ' : FixesFieldInCyclotomicClosure P.alpha.field σ := by
      have heq := P.alpha.pullback_field
        (restrictedIntersectionEquiv N H E hNE).toMonoidHom
        (restrictedIntersectionEquiv N H E hNE).surjective
      exact heq ▸ hσ
    obtain ⟨Q⟩ := P.coefficient_returns σ hσ'
    exact ⟨Q.restrict E⟩

@[simp]
theorem restrict_alpha_field (P : CyclotomicMatchedPairData N H theta A)
    (E : Subgroup Ω) (hNE : N ≤ E) : (P.restrict E hNE).alpha.field = P.alpha.field :=
  P.alpha.pullback_field (restrictedIntersectionEquiv N H E hNE).toMonoidHom
    (restrictedIntersectionEquiv N H E hNE).surjective

@[simp]
theorem restrict_scalarCharacter (P : CyclotomicMatchedPairData N H theta A)
    (E : Subgroup Ω) (hNE : N ≤ E)
    (d : Subgroup.centralizer (N.subgroupOf E : Set E)) :
    (P.restrict E hNE).scalarCharacter d =
      P.scalarCharacter (restrictedCentralizerInclusion N E hNE d) := rfl

end CyclotomicMatchedPairData
end Feit
