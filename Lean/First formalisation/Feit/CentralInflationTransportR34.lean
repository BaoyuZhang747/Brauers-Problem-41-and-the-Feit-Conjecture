import Feit.CentralInflationMatchedPairR11
import Feit.VirtualFiberProductTransport
import Feit.CyclotomicMatchedCharacterTransport
import Feit.MatchedTensorNormal

/-! Transport the same ordinary upper/lower characters and quotient line to
the literal automorphism subgroup before applying the existing central
inflation construction. No universal-cover or lower-faithfulness premise. -/

noncomputable section
namespace Feit.CentralInflationTransportR34

open CentralInflationGeometryR11 CentralInflationSupplementR11
open CentralInflationCharactersR11 VirtualFiberProduct

universe u

section CharacterTransport
variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

/-- The coefficient value is pulled back by the very same group isomorphism. -/
theorem pullback_closureValue (e : G ≃* H) (X : Irr H) (g : G) :
    (pullbackIrr e X).closureValue g = X.closureValue (e g) := by
  apply Subtype.ext
  simp only [Irr.closureValue_coe, pullbackIrr_apply]

/-- An actual scalar return transports without choosing a different line. -/
theorem pullback_return (e : G ≃* H) (X : Irr H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (a : H →* ℂˣ)
    (h : Irr.galoisConjugate hH sigma X = X.twist a) :
    Irr.galoisConjugate hG sigma (pullbackIrr e X) =
      (pullbackIrr e X).twist (a.comp e.toMonoidHom) := by
  ext g
  have hv := congrArg (fun Z : Irr H => Z (e g)) h
  simpa only [Irr.galoisConjugate_apply, Irr.twist_apply, pullbackIrr_apply,
    pullback_closureValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hv
end CharacterTransport

variable {G N : Type u} [Group G] [Finite G] [Group N] [Finite N]
  (B : Subgroup (MulAut N)) (hB : ∀ n : N, MulAut.conj n ∈ B)
  (e : G ≃* B) (S U : Subgroup G) [S.Normal]
  (hS : S.map e.toMonoidHom = innerSubgroup B hB)

local instance finiteB : Finite B := action_finite B

/-- The image subgroup is retained literally, not replaced by a complement. -/
def transportedLower : Subgroup B := U.map e.toMonoidHom

/-- The original normal subgroup identifies with the actual inner subgroup. -/
def innerEquiv : S ≃* innerSubgroup B hB :=
  (e.subgroupMap S).trans (MulEquiv.subgroupCongr hS)

@[simp] theorem innerEquiv_coe (s : S) :
    (innerEquiv B hB e S hS s : B) = e s := rfl

@[simp] theorem innerEquiv_symm_coe (s : innerSubgroup B hB) :
    ((innerEquiv B hB e S hS).symm s : G) = e.symm s := by
  apply e.injective
  rw [e.apply_symm_apply]
  exact congrArg Subtype.val ((innerEquiv B hB e S hS).apply_symm_apply s)

/-- The same intersection is transported through the same ambient map. -/
def intersectionEquiv : (S ⊓ U : Subgroup G) ≃*
    (innerSubgroup B hB ⊓ transportedLower B e U : Subgroup B) :=
  (e.subgroupMap (S ⊓ U)).trans (MulEquiv.subgroupCongr (by
    change (S ⊓ U).map e.toMonoidHom = _
    rw [Subgroup.map_inf S U e.toMonoidHom e.injective, hS]
    rfl))

@[simp] theorem intersectionEquiv_coe (s : (S ⊓ U : Subgroup G)) :
    (intersectionEquiv B hB e S U hS s : B) = e s := rfl

@[simp] theorem intersectionEquiv_symm_coe
    (s : (innerSubgroup B hB ⊓ transportedLower B e U : Subgroup B)) :
    ((intersectionEquiv B hB e S U hS).symm s : G) = e.symm s := by
  apply e.injective
  rw [e.apply_symm_apply]
  exact congrArg Subtype.val ((intersectionEquiv B hB e S U hS).apply_symm_apply s)

/-- The common quotient line uses this exact quotient isomorphism. -/
def quotientEquiv : G ⧸ S ≃* B ⧸ innerSubgroup B hB :=
  QuotientGroup.congr S (innerSubgroup B hB) e hS

@[simp] theorem quotientEquiv_symm_mk (b : B) :
    (quotientEquiv B hB e S hS).symm
      (QuotientGroup.mk' (innerSubgroup B hB) b) =
        QuotientGroup.mk' S (e.symm b) := by
  apply (quotientEquiv B hB e S hS).injective
  rw [MulEquiv.apply_symm_apply]
  change QuotientGroup.mk' (innerSubgroup B hB) b =
    QuotientGroup.mk' (innerSubgroup B hB) (e (e.symm b))
  rw [e.apply_symm_apply]

/-- The original restriction of the original lower character. -/
def originalLower (Y : Irr U)
    (hY : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ U ≤ U)))) :
    OrdinaryIrreducibleCharacter (S ⊓ U : Subgroup G) where
  dimension := Y.realization.dimension
  representation := Y.realization.representation.comp
    (Subgroup.inclusion (inf_le_right : S ⊓ U ≤ U))
  irreducible := hY

variable (X : Irr G) (Y : Irr U)
  (hX : Representation.IsIrreducible
    (X.realization.representation.comp S.subtype))
  (hY : Representation.IsIrreducible (Y.realization.representation.comp
    (Subgroup.inclusion (inf_le_right : S ⊓ U ≤ U))))

include hS hX in
/-- Irreducibility of the upper restriction is preserved, not supplied again. -/
theorem transported_upper_irreducible : Representation.IsIrreducible
    ((pullbackIrr e.symm X).realization.representation.comp
      (innerSubgroup B hB).subtype) := by
  let R : OrdinaryIrreducibleCharacter S :=
    { dimension := X.realization.dimension
      representation := X.realization.representation.comp S.subtype
      irreducible := hX }
  let T := R.pullbackOfEquiv (innerEquiv B hB e S hS).symm
  letI : Representation.IsIrreducible T.representation := T.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq T.representation
    ((pullbackIrr e.symm X).realization.representation.comp
      (innerSubgroup B hB).subtype)
  funext s
  change X.realization.character ((innerEquiv B hB e S hS).symm s : G) =
    (pullbackIrr e.symm X).realization.character (s : B)
  rw [Irr.realization_character, Irr.realization_character, pullbackIrr_apply,
    innerEquiv_symm_coe]

include hS hY in
/-- Irreducibility of the same lower restriction is preserved. -/
theorem transported_lower_irreducible : Representation.IsIrreducible
    ((pullbackIrr (e.subgroupMap U).symm Y).realization.representation.comp
      (Subgroup.inclusion (inf_le_right :
        innerSubgroup B hB ⊓ transportedLower B e U ≤ transportedLower B e U))) := by
  let T := (originalLower S U Y hY).pullbackOfEquiv
    (intersectionEquiv B hB e S U hS).symm
  letI : Representation.IsIrreducible T.representation := T.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq T.representation
    ((pullbackIrr (e.subgroupMap U).symm Y).realization.representation.comp
      (Subgroup.inclusion (inf_le_right :
        innerSubgroup B hB ⊓ transportedLower B e U ≤ transportedLower B e U)))
  funext s
  change Y.realization.character
      ⟨((intersectionEquiv B hB e S U hS).symm s : G),
        ((intersectionEquiv B hB e S U hS).symm s).property.2⟩ =
    (pullbackIrr (e.subgroupMap U).symm Y).realization.character
      ⟨(s : B), s.property.2⟩
  rw [Irr.realization_character, Irr.realization_character, pullbackIrr_apply]
  congr 1

include hS in
/-- The transported lower restriction has exactly the original value field. -/
theorem transported_lower_field :
    (lowerRestriction B hB (transportedLower B e U)
      (pullbackIrr (e.subgroupMap U).symm Y)
      (transported_lower_irreducible B hB e S U hS Y hY)).field =
        (originalLower S U Y hY).field := by
  apply OrdinaryIrreducibleCharacter.field_eq_of_equiv_trace _ _
    (intersectionEquiv B hB e S U hS).symm
  intro s
  change (pullbackIrr (e.subgroupMap U).symm Y).realization.character
      ⟨(s : B), s.property.2⟩ =
    Y.realization.character
      ⟨((intersectionEquiv B hB e S U hS).symm s : G),
        ((intersectionEquiv B hB e S U hS).symm s).property.2⟩
  rw [Irr.realization_character, Irr.realization_character, pullbackIrr_apply]
  congr 1

include hS hX in
/-- The original prescribed character is recovered after central inflation;
the lower field and degree are those of the same original lower character. -/
theorem exists_original_realization
    (hG : BrauerRealisationInput G) (hU : BrauerRealisationInput U)
    (hBB : BrauerRealisationInput B)
    (hBU : BrauerRealisationInput (transportedLower B e U))
    (hSup : S ⊔ U = ⊤) (hProper : S ⊓ U < S)
    (hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (originalLower S U Y hY).field sigma →
        ∃ a : G ⧸ S →* ℂˣ,
          Irr.galoisConjugate hG sigma X =
            X.twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hU sigma Y =
            Y.twist (a.comp ((QuotientGroup.mk' S).comp U.subtype)))
    (chi : OrdinaryIrreducibleCharacter N)
    (hchi : ∀ n : N, X (e.symm (innerMap B hB n)) = chi.character n) :
    ∃ P : CyclotomicMatchedPairRealization N chi B,
      P.pair.alpha.field = (originalLower S U Y hY).field ∧
      P.pair.alpha.degree = Y.degree := by
  let X' := pullbackIrr e.symm X
  let Y' : Irr (transportedLower B e U) := pullbackIrr (e.subgroupMap U).symm Y
  have hx := transported_upper_irreducible B hB e S hS X hX
  have hy := transported_lower_irreducible B hB e S U hS Y hY
  have hs : innerSubgroup B hB ⊔ transportedLower B e U = ⊤ := by
    rw [← hS]
    change S.map e.toMonoidHom ⊔ U.map e.toMonoidHom = ⊤
    rw [← Subgroup.map_sup, hSup]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  have hp : innerSubgroup B hB ⊓ transportedLower B e U < innerSubgroup B hB := by
    have ht := (Subgroup.map_lt_map_iff_of_injective
      (f := e.toMonoidHom) e.injective).mpr hProper
    rw [Subgroup.map_inf S U e.toMonoidHom e.injective, hS] at ht
    exact ht
  have hr : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure
        (lowerRestriction B hB (transportedLower B e U) Y' hy).field sigma →
        ∃ a : B ⧸ innerSubgroup B hB →* ℂˣ,
          Irr.galoisConjugate hBB sigma X' =
            X'.twist (a.comp (QuotientGroup.mk' (innerSubgroup B hB))) ∧
          Irr.galoisConjugate hBU sigma Y' =
            Y'.twist (a.comp ((QuotientGroup.mk' (innerSubgroup B hB)).comp
              (transportedLower B e U).subtype)) := by
    intro sigma hfix
    have hfix' : FixesFieldInCyclotomicClosure
        (originalLower S U Y hY).field sigma := by
      have hfield : (lowerRestriction B hB (transportedLower B e U) Y' hy).field =
          (originalLower S U Y hY).field :=
        transported_lower_field B hB e S U hS Y hY
      exact hfield ▸ hfix
    obtain ⟨a, haX, haY⟩ := hReturn sigma hfix'
    let a' := a.comp (quotientEquiv B hB e S hS).symm.toMonoidHom
    refine ⟨a', ?_, ?_⟩
    · have ht := pullback_return e.symm X hBB hG sigma
        (a.comp (QuotientGroup.mk' S)) haX
      have heq : a'.comp (QuotientGroup.mk' (innerSubgroup B hB)) =
          (a.comp (QuotientGroup.mk' S)).comp e.symm.toMonoidHom := by
        ext b
        simp only [a', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          quotientEquiv_symm_mk]
      simpa only [X', heq] using ht
    · apply Irr.ext
      intro b
      let t : transportedLower B e U →* ℂˣ :=
        a'.comp ((QuotientGroup.mk' (innerSubgroup B hB)).comp
          (transportedLower B e U).subtype)
      have hv := congrArg (fun Z : Irr U => Z ((e.subgroupMap U).symm b)) haY
      rw [Irr.galoisConjugate_apply, Irr.twist_apply] at hv
      have hyval : Y' b = Y ((e.subgroupMap U).symm b) :=
        pullbackIrr_apply (e.subgroupMap U).symm Y b
      have hc : Y'.closureValue b = Y.closureValue ((e.subgroupMap U).symm b) := by
        apply Subtype.ext
        exact (Irr.closureValue_coe Y' b).trans
          (hyval.trans (Irr.closureValue_coe Y ((e.subgroupMap U).symm b)).symm)
      have ht : t b = (a.comp ((QuotientGroup.mk' S).comp U.subtype))
          ((e.subgroupMap U).symm b) := by
        change a ((quotientEquiv B hB e S hS).symm
          (QuotientGroup.mk' (innerSubgroup B hB) (b : B))) =
            a (QuotientGroup.mk' S (e.symm (b : B)))
        rw [quotientEquiv_symm_mk]
      calc
        (Irr.galoisConjugate hBU sigma Y') b =
            (sigma (Y'.closureValue b) : ℂ) :=
          Irr.galoisConjugate_apply hBU sigma Y' b
        _ = (sigma (Y.closureValue ((e.subgroupMap U).symm b)) : ℂ) :=
          congrArg (fun z : cyclotomicClosure => (sigma z : ℂ)) hc
        _ = ((a.comp ((QuotientGroup.mk' S).comp U.subtype))
            ((e.subgroupMap U).symm b) : ℂ) * Y ((e.subgroupMap U).symm b) := hv
        _ = (t b : ℂ) * Y' b := by rw [ht, hyval]
        _ = (Y'.twist t) b := (Irr.twist_apply Y' t b).symm
  let P := CentralInflationMatchedPairR11.realization B hB
    (transportedLower B e U) X' Y' hx hy hBB hBU hs hp hr
  have hc : ∀ n : P.normal,
      (P.pair.upper.character (n : P.ambient) : ℂ) =
        chi.character (P.normalEquiv n) := by
    intro n
    calc
      (P.pair.upper.character (n : P.ambient) : ℂ) =
          (inflatedCharacter B hB X' hx).character (P.normalEquiv n) :=
        P.upper_affords_prescribed n
      _ = X (e.symm (innerMap B hB (P.normalEquiv n))) := by
        rw [inflatedCharacter_apply, pullbackIrr_apply]
      _ = chi.character (P.normalEquiv n) := hchi _
  let Q : CyclotomicMatchedPairRealization N chi B :=
    { ambient := P.ambient
      normal := P.normal
      lower := P.lower
      normalEquiv := P.normalEquiv
      actionGroup := P.actionGroup
      pair := P.pair.withPrescribedNormal chi P.normalEquiv hc
      action_image := P.action_image }
  refine ⟨Q, ?_, ?_⟩
  · change P.pair.alpha.field = (originalLower S U Y hY).field
    exact (CentralInflationMatchedPairR11.realization_lower_field B hB
      (transportedLower B e U) X' Y' hx hy hBB hBU hs hp hr).trans
        (transported_lower_field B hB e S U hS Y hY)
  · change Y'.realization.degree = Y.degree
    exact pullbackIrr_degree (e.subgroupMap U).symm Y

end Feit.CentralInflationTransportR34
