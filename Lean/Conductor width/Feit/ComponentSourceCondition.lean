import Feit.ComponentOuterSource
import Feit.CyclotomicMatchedPairs

/-!
# A witnessed source condition with the prescribed abstract normal group

The ambient finite group and its actual normal subgroup are existential
data. An explicit group isomorphism identifies that subgroup with the
prescribed group, transports the trace character, and transports the whole
action image. Thus this interface does not replace the prescribed character
or action by an unrelated isomorphic group. No source-condition witness is
asserted here.
-/

noncomputable section

namespace Feit

universe u

/-- A genuine matched pair for an abstract group and character, with the
normal-group identification and the exact transported action image recorded. -/
structure CyclotomicMatchedPairRealization
    (T : Type u) [Group T] (ρ : OrdinaryIrreducibleCharacter T)
    (C : Subgroup (MulAut T)) where
  ambient : Type u
  [ambientGroup : Group ambient]
  [ambientFinite : Finite ambient]
  normal : Subgroup ambient
  lower : Subgroup ambient
  [normal_normal : normal.Normal]
  normalEquiv : normal ≃* T
  actionGroup : Subgroup (MulAut normal)
  pair : CyclotomicMatchedPairData normal lower (ρ.pullbackOfEquiv normalEquiv) actionGroup
  action_image : actionGroup.map (MulAut.congr normalEquiv).toMonoidHom = C

attribute [instance] CyclotomicMatchedPairRealization.ambientGroup
attribute [instance] CyclotomicMatchedPairRealization.ambientFinite
attribute [instance] CyclotomicMatchedPairRealization.normal_normal

namespace CyclotomicMatchedPairRealization

variable {T : Type u} [Group T] {ρ : OrdinaryIrreducibleCharacter T}
  {C : Subgroup (MulAut T)} (P : CyclotomicMatchedPairRealization T ρ C)

/-- The action on the prescribed abstract group, obtained by actual transport. -/
def action : P.ambient →* MulAut T :=
  ((MulAut.congr P.normalEquiv).toMonoidHom.comp P.actionGroup.subtype).comp P.pair.action

theorem action_range : P.action.range = C := by
  calc
    P.action.range = P.actionGroup.map (MulAut.congr P.normalEquiv).toMonoidHom := by
      ext a
      constructor
      · rintro ⟨ω, rfl⟩
        exact ⟨P.pair.action ω, (P.pair.action ω).property, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨ω, hω⟩ := P.pair.action_surjective ⟨b, hb⟩
        exact ⟨ω, congrArg (fun b : P.actionGroup => MulAut.congr P.normalEquiv b.val) hω⟩
    _ = C := P.action_image

theorem action_on_normal (ω : P.ambient) (n : P.normal) :
    P.action ω (P.normalEquiv n) =
      P.normalEquiv ((P.pair.action ω : MulAut P.normal) n) := by
  change P.normalEquiv ((P.pair.action ω : MulAut P.normal)
    (P.normalEquiv.symm (P.normalEquiv n))) = _
  rw [P.normalEquiv.symm_apply_apply]

theorem upper_affords_prescribed (n : P.normal) :
    (P.pair.upper.character (n : P.ambient) : ℂ) = ρ.character (P.normalEquiv n) :=
  P.pair.upper_affords n

end CyclotomicMatchedPairRealization

namespace OrdinaryIrreducibleCharacter

variable {T : Type u} [Group T] (ρ : OrdinaryIrreducibleCharacter T)

theorem inner_le_automorphismStabilizer : innerAutomorphisms T ≤ ρ.automorphismStabilizer := by
  rintro a ⟨t, rfl⟩ x
  exact ρ.character_conj x t

/-- The image convention for the outer stabilizer has exactly the literal
character stabilizer as its full inverse image. -/
theorem outer_stabilizer_preimage :
    (ρ.automorphismStabilizer.map (outerAutomorphismMap T)).comap (outerAutomorphismMap T) =
      ρ.automorphismStabilizer := by
  apply Subgroup.comap_map_eq_self
  rw [show (outerAutomorphismMap T).ker = innerAutomorphisms T from QuotientGroup.ker_mk' _]
  exact ρ.inner_le_automorphismStabilizer

/-- Thus the source condition can equivalently specify a subgroup of the
outer stabilizer or require its full preimage to fix the character. -/
theorem outer_subgroup_le_stabilizer_image_iff
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T)) :
    B ≤ ρ.automorphismStabilizer.map (outerAutomorphismMap T) ↔
      B.comap (outerAutomorphismMap T) ≤ ρ.automorphismStabilizer := by
  constructor
  · intro h
    have h' : B.comap (outerAutomorphismMap T) ≤
        (ρ.automorphismStabilizer.map (outerAutomorphismMap T)).comap (outerAutomorphismMap T) :=
      Subgroup.comap_mono h
    rwa [ρ.outer_stabilizer_preimage] at h'
  · intro h b hb
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (innerAutomorphisms T) b
    exact ⟨a, h hb, rfl⟩

end OrdinaryIrreducibleCharacter

/-- The literal source condition for a selected universal cover: every
ordinary irreducible character and every nilpotent subgroup of its outer
stabilizer has a matched pair over the full inverse image. The outer
stabilizer is represented as its actual image in `Aut(T)/Inn(T)`. -/
def CyclotomicSourceCondition (T : Type u) [Group T] : Prop :=
  ∀ (ρ : OrdinaryIrreducibleCharacter T)
    (B : Subgroup (MulAut T ⧸ innerAutomorphisms T)),
    Group.IsNilpotent B →
    B ≤ ρ.automorphismStabilizer.map (outerAutomorphismMap T) →
    Nonempty (CyclotomicMatchedPairRealization T ρ (B.comap (outerAutomorphismMap T)))

/-- The condition is attached to this specified universal cover. It does not
silently quantify over different cover models. -/
def CyclotomicSourceConditionOnCover {T S : Type u} [Group T] [Group S]
    (_C : UniversalPerfectCentralCover T S) : Prop := CyclotomicSourceCondition T

namespace ComponentWreathEmbedding

variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = UniversalProductCoordinates.productProjection C)
  (A : Subgroup (MulAut N)) (hA : ∀ n : N, MulAut.conj n ∈ A)
  [Group.IsNilpotent (A ⧸ innerSubgroup A)]
  (θ : OrdinaryIrreducibleCharacter N)
  (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)
  (χ : I → OrdinaryIrreducibleCharacter T)
  (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x) (i₀ : I)

include hF hA hθ hχ in
/-- Specialize the source condition to the derived nilpotent outer image;
the resulting matched pair has exactly the actual point-stabilizer image. -/
theorem source_realization (hsource : CyclotomicSourceCondition T) :
    Nonempty (CyclotomicMatchedPairRealization T (χ i₀)
      (PermutationWreathProduct.coordinateImage
        (restrictedWreath C hna F φ hc hcompat A) i₀)) := by
  have hb := sourceImage_properties C hna F hF φ hc hcompat A hA θ hθ χ hχ i₀
  have hp := hsource (χ i₀) (outerImage C hna F φ hc hcompat A i₀) hb.1 hb.2.2.1
  rwa [hb.2.1] at hp

end ComponentWreathEmbedding

end Feit
