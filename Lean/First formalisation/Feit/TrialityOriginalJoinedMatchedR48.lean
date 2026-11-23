import Feit.ExceptionalProperLeviCyclicRelationR33

/-! The retained final proper-Levi construction, applied to the SAME
ordinary pair already constructed by primary joining. This is an internal
bridge: callers must construct its common-return pair. It adds no global
cohomology source and no fresh local extension. The exact lower character,
its field and both ordinary traces survive the matched-pair construction. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityOriginalJoinedMatchedR48
open CharacterExtensions CoprimeMultiplicitySourceGeometryR2

/-- Convert one constructed original ordinary pair into its matrix pair. -/
theorem same_pair_to_matched
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H=⊤) (hproper : N ⊓ H<N)
    (hcentral : Subgroup.centralizer (N : Set A)=⊥)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (X : CharacterExtensions N chi) (Y : CharacterExtensions (N.subgroupOf H) theta)
    (hBA : BrauerRealisationInput A) (hBH : BrauerRealisationInput H)
    (hreturn : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure theta.field tau → ∃ line : A ⧸ N →* ℂˣ,
        (∀ a : A, (tau (X.val.closureValue a) : ℂ)=
          (line (QuotientGroup.mk' N a) : ℂ)*X a) ∧
        (∀ h : H, (tau (Y.val.closureValue h) : ℂ)=
          (line (QuotientGroup.mk' N (h : A)) : ℂ)*Y h)) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha=theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field=theta.field ∧
      (∀ a : A, (P.upper.character a : ℂ)=X a) ∧
      (∀ h : H, (P.lower.character h : ℂ)=Y h) := by
  have hC : VirtualDiagonalCentralizer.centralizer N ≤ H := by
    rw [show VirtualDiagonalCentralizer.centralizer N=⊥ from hcentral]
    exact bot_le
  have hc (c : VirtualDiagonalCentralizer.centralizer N) : (c : A)=1 := by
    apply Subgroup.mem_bot.mp
    rw [← hcentral]
    exact c.property
  let low := theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm
  have hlow : low.field=theta.field :=
    (theta.realization.pullback_field _ (intersectionEquiv N H).symm.surjective).trans
      theta.realization_field
  let R := (hBA.realise X.val.realization).representation
  let T := (hBH.realise Y.val.realization).representation
  have hR : ∀ n : N, (R.character (n : A) : ℂ)=chi.realization.character n := by
    intro n
    exact ((hBA.realise X.val.realization).affords n.val).trans
      ((congrFun X.val.realization_character n.val).trans
        ((X.property n).trans (congrFun chi.realization_character n).symm))
  have hT : ∀ m : (N ⊓ H : Subgroup A),
      (T.character ⟨m.val,m.property.2⟩ : ℂ)=low.character m := by
    intro m
    have hy := Y.property ((intersectionEquiv N H).symm m)
    change Y ⟨m.val,m.property.2⟩=theta ((intersectionEquiv N H).symm m) at hy
    exact ((hBH.realise Y.val.realization).affords _).trans
      ((congrFun Y.val.realization_character _).trans
        (hy.trans (congrFun theta.realization_character _).symm))
  let geo := geometry N H hcover hC hproper
  let P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N) :=
    cyclotomicMatchedPairOfRepresentations N H chi.realization low geo R T hR hT
      (1 : Subgroup.centralizer (N : Set A) →* cyclotomicClosureˣ)
      (by intro c v; rw [hc c,map_one]; simp)
      (by
        intro c v
        have he : (⟨c.val,geo.centralizer_le c.property⟩ : H)=1 := Subtype.ext (hc c)
        rw [he,map_one]
        simp)
      (by
        intro tau hfix
        have ht : FixesFieldInCyclotomicClosure theta.field tau := by rwa [hlow] at hfix
        obtain ⟨line,hx,hy⟩ := hreturn tau ht
        have hxI : Irr.galoisConjugate hBA tau X.val =
            X.val.twist (line.comp (QuotientGroup.mk' N)) := by
          apply Irr.ext
          intro a
          simpa only [Irr.galoisConjugate_apply,Irr.twist_apply,MonoidHom.comp_apply] using hx a
        have hyI : Irr.galoisConjugate hBH tau Y.val =
            Y.val.twist (line.comp ((QuotientGroup.mk' N).comp H.subtype)) := by
          apply Irr.ext
          intro h
          simpa only [Irr.galoisConjugate_apply,Irr.twist_apply,MonoidHom.comp_apply,
            Subgroup.subtype_apply] using hy h
        obtain ⟨Q,_⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          N H X.val Y.val hBA hBH tau line hxI hyI
        exact ⟨Q⟩)
  refine ⟨P,rfl,hlow,?_,?_⟩
  · intro a
    exact ((hBA.realise X.val.realization).affords a).trans
      (congrFun X.val.realization_character a)
  · intro h
    exact ((hBH.realise Y.val.realization).affords h).trans
      (congrFun Y.val.realization_character h)

#check same_pair_to_matched
end Feit.TrialityOriginalJoinedMatchedR48
