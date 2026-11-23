import Feit.CentralInflationCharactersR11
import Feit.CentralInflationSourceR11
import Feit.QuotientCharacterCommonReturnR11
import Feit.CyclotomicMatchedPullback
import Feit.ComponentSourceCondition

/-! The literal central-inflation construction. Both coefficient models are
fixed on A and U before any coefficient automorphism is considered. -/

noncomputable section
namespace Feit.CentralInflationMatchedPairR11

open CentralInflationGeometryR11 CentralInflationSupplementR11
open CentralInflationCharactersR11

universe u
variable {N : Type u} [Group N] [Finite N] (A : Subgroup (MulAut N))
  (hA : ∀ n : N, MulAut.conj n ∈ A) (U : Subgroup A)

local instance finiteAction : Finite A := action_finite A

variable (X : Irr A) (Y : Irr U)
  (hX : Representation.IsIrreducible
    (X.realization.representation.comp (innerSubgroup A hA).subtype))
  (hY : Representation.IsIrreducible
    (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : innerSubgroup A hA ⊓ U ≤ U))))
  (hBA : BrauerRealisationInput A) (hBU : BrauerRealisationInput U)
  (hSup : innerSubgroup A hA ⊔ U = ⊤)
  (hProper : innerSubgroup A hA ⊓ U < innerSubgroup A hA)
  (hReturn : ∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    FixesFieldInCyclotomicClosure (lowerRestriction A hA U Y hY).field σ →
      ∃ a : A ⧸ innerSubgroup A hA →* ℂˣ,
        Irr.galoisConjugate hBA σ X =
          X.twist (a.comp (QuotientGroup.mk' (innerSubgroup A hA))) ∧
        Irr.galoisConjugate hBU σ Y =
          Y.twist (a.comp ((QuotientGroup.mk' (innerSubgroup A hA)).comp U.subtype)))

/-- Construct all matched-pair clauses on the actual semidirect product.
The entire new centralizer acts trivially because it is the projection kernel. -/
def matchedPair :
    CyclotomicMatchedPairData (normal A) (lower A hA U)
      ((inflatedCharacter A hA X hX).pullbackOfEquiv (normalEquiv A).symm)
      (conjugationImage (normal A)) := by
  let R₀ := (hBA.realise X.realization).representation
  let T₀ := (hBU.realise Y.realization).representation
  let R := R₀.comp (projection A hA)
  let T := T₀.comp (lowerMap A hA U)
  let geo := CentralInflationSourceR11.geometry_of_sup_top A hA U hSup hProper
  refine cyclotomicMatchedPairOfRepresentations (normal A) (lower A hA U)
    ((inflatedCharacter A hA X hX).pullbackOfEquiv (normalEquiv A).symm)
    (intersectionCharacter A hA U Y hY) geo R T ?_ ?_
    (1 : Subgroup.centralizer (normal A : Set (Ambient A)) →* cyclotomicClosureˣ)
    ?_ ?_ ?_
  · intro n
    change (R₀.character (projection A hA n) : ℂ) = _
    rw [normal_character_apply]
    exact ((hBA.realise X.realization).affords _).trans
      (congrFun X.realization_character _)
  · intro m
    change (T₀.character (lowerMap A hA U ⟨(m : Ambient A), m.property.2⟩) : ℂ) = _
    rw [intersectionCharacter_apply]
    exact ((hBU.realise Y.realization).affords _).trans
      (congrFun Y.realization_character _)
  · intro d v
    have hd : projection A hA d.val = 1 := by
      have hm : d.val ∈ (projection A hA).ker := by
        rw [← centralizer_eq A hA]
        exact d.property
      exact hm
    change R₀ (projection A hA d.val) v = (1 : cyclotomicClosure) • v
    rw [hd, map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro d v
    have hd : projection A hA d.val = 1 := by
      have hm : d.val ∈ (projection A hA).ker := by
        rw [← centralizer_eq A hA]
        exact d.property
      exact hm
    have hl : lowerMap A hA U ⟨d.val, geo.centralizer_le d.property⟩ = 1 := by
      apply Subtype.ext
      exact hd
    change T₀ (lowerMap A hA U ⟨d.val, geo.centralizer_le d.property⟩) v =
      (1 : cyclotomicClosure) • v
    rw [hl, map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro σ hσ
    obtain ⟨a, haX, haY⟩ := hReturn σ
      (by simpa only [intersectionCharacter_field] using hσ)
    obtain ⟨Q, hQ⟩ := QuotientCharacterCommonReturnR11.exists_common_return
      (innerSubgroup A hA) U X Y hBA hBU σ a haX haY
    exact ⟨CyclotomicMatchedPullback.coefficientReturn
      (projection A hA) (normal A) (normal_le A hA) Q⟩

/-- The original abstract N, inflated character and full action subgroup A
are retained through the literal embedded-normal equivalence. -/
def realization : CyclotomicMatchedPairRealization N (inflatedCharacter A hA X hX) A where
  ambient := Ambient A
  normal := normal A
  lower := lower A hA U
  normalEquiv := (normalEquiv A).symm
  actionGroup := conjugationImage (normal A)
  pair := matchedPair A hA U X Y hX hY hBA hBU hSup hProper hReturn
  action_image := conjugationImage_transport A hA

/-- The lower field is exactly that of the original restriction Y to S inf U. -/
theorem realization_lower_field :
    (realization A hA U X Y hX hY hBA hBU hSup hProper hReturn).pair.alpha.field =
      (lowerRestriction A hA U Y hY).field :=
  intersectionCharacter_field A hA U Y hY

include hBA hBU hSup hProper hReturn in
/-- The original manuscript hypotheses imply its literal source conclusion.
The field inclusion is retained; the constructor also derives it from returns. -/
theorem exists_source_realization
    (hFields : (upperRestriction A hA X hX).field ≤ (lowerRestriction A hA U Y hY).field) :
    ∃ P : CyclotomicMatchedPairRealization N (inflatedCharacter A hA X hX) A,
      P.pair.alpha.field = (lowerRestriction A hA U Y hY).field := by
  exact ⟨realization A hA U X Y hX hY hBA hBU hSup hProper hReturn,
    realization_lower_field A hA U X Y hX hY hBA hBU hSup hProper hReturn⟩

end Feit.CentralInflationMatchedPairR11
