import Feit.E6TwistedTwoOriginalMatchedR45
import Feit.E6FullAutomorphismModelTransportR46

/-! Stronger endpoint extraction for twisted E6 involution Step4.
The already checked construction is reused to retain its SAME chosen upper
and lower extensions, rational proper lower restriction, common quotient
line and natural actor map. It additionally exports the literal full-Aut(N)
upper extension. No new HC theory or Galois-compatible outcome is assumed.
The original parabolic geometry/cover dictionary remains explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E6TwistedTwoOriginalWitnessR46
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open E6TwistedTwoOriginalMatchedR45 E6FullAutomorphismModelTransportR46
open CentralInflationGeometryR11 CentralInflationTransportR34

private theorem ordinary_return {G : Type} [Group G] [Finite G]
    (X : OrdinaryIrreducibleCharacter G) (hG : BrauerRealisationInput G)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : G →* cyclotomicClosureˣ)
    (hreturn : ∀ g, sigma (X.closureCharacter g) =
      (ell g : cyclotomicClosure) * X.closureCharacter g) :
    Irr.galoisConjugate hG sigma (Irr.ofOrdinary X) =
      (Irr.ofOrdinary X).twist ((Units.map cyclotomicClosure.subtype.toMonoidHom).comp ell) := by
  ext g
  rw [Irr.galoisConjugate_apply, Irr.twist_apply]
  have hc : (Irr.ofOrdinary X).closureValue g = X.closureCharacter g := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe,
      Irr.coe_ofOrdinary]
  rw [hc, hreturn]
  rfl

variable {A : Type} [Group A] [Finite A]

theorem original_two_compatible_witnesses
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    (theta : Irr (D.subgroupOf H))
    (htheta : ∀ a : H, ∀ m : D.subgroupOf H,
      theta (conjugationAction (D.subgroupOf H) a m) = theta m)
    (hcoeff : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) m,
      sigma (theta.closureValue m) = theta.closureValue m)
    (chi psi : Irr D) (hdegree : chi.degree ≠ psi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf D)
      (intersectionCharacter D H theta) = fun d => chi d + psi d)
    {J : Type} [Group J] (iJ : J →* (S ⊓ H : Subgroup A))
    (hJ : Representation.IsIrreducible
      ((theta.realization.representation.comp (lowerMap D H S hSD)).comp iJ))
    [IsMulCommutative (D ⧸ S.subgroupOf D)]
    {T : Type} [Group T] (s : T) (hs : orderOf s = 2)
    (series : T → Set (Irr D))
    (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
    (z : (D ⧸ S.subgroupOf D →* ℂˣ) → T)
    (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
    (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
    (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
      c.twist (ell.comp (QuotientGroup.mk' (S.subgroupOf D))) ∈ series (s * z ell))
    (hmember : ∀ b, branch chi psi b ∈ series s)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a x, (j a x : A) = a * (x : A) * a⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (b : Bool) (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = branch chi psi b
      ⟨(pi n : A), hSD (pi n).property⟩)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hH : BrauerRealisationInput H) (hDH : BrauerRealisationInput (D.subgroupOf H))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ (X0 : OrdinaryIrreducibleCharacter A) (Y0 : OrdinaryIrreducibleCharacter H),
      (∀ m : D.subgroupOf H, Y0.character (m : H) = theta m) ∧
      (∀ d : D, X0.character (d : A) = branch chi psi b d) ∧
      ∃ hYirr : Representation.IsIrreducible
        ((Irr.ofOrdinary Y0).realization.representation.comp
          (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))),
      (originalLower S H (Irr.ofOrdinary Y0) hYirr).field = ⊥ ∧
      (∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        ∃ a : A ⧸ S →* ℂˣ,
          Irr.galoisConjugate hA sigma (Irr.ofOrdinary X0) =
            (Irr.ofOrdinary X0).twist (a.comp (QuotientGroup.mk' S)) ∧
          Irr.galoisConjugate hH sigma (Irr.ofOrdinary Y0) =
            (Irr.ofOrdinary Y0).twist
              (a.comp ((QuotientGroup.mk' S).comp H.subtype))) ∧
      ∃ e : A ≃* chiN.automorphismStabilizer,
        (∀ a, (e a : MulAut N) = lift a) ∧
        chiN.automorphismStabilizer = ⊤ ∧
        ∃ XFull : OrdinaryIrreducibleCharacter (MulAut N),
          (∀ a, XFull.character (lift a) = X0.character a) ∧
          ∀ n, XFull.character (MulAut.conj n) = chiN.character n := by
  classical
  have hcoverD : D ⊔ H = ⊤ := by
    apply top_unique
    rw [← hcover]
    exact sup_le_sup_right hSD H
  obtain ⟨Y0, Xs, hY0, hXs, hreturns⟩ := exists_original_two_common_return
    D H hcoverD theta htheta hcoeff chi psi hdegree hdecomp hD hH
  let X := Irr.ofOrdinary (Xs b)
  let Y := Irr.ofOrdinary Y0
  obtain ⟨rho0, hrho0⟩ := E6InvolutionOriginalRestrictionR44.actual_restriction
    (S.subgroupOf D) s hs series hpartition z hz hcentral htwist (hmember b)
  let rho := rho0.pullbackOfEquiv (Subgroup.subgroupOfEquivOfLe hSD).symm
  have hrho (x : S) : rho.character x = branch chi psi b ⟨x, hSD x.property⟩ := by
    change rho0.character ((Subgroup.subgroupOfEquivOfLe hSD).symm x) = _
    rw [hrho0]
    rfl
  have hXrho (x : S) : X (x : A) = rho.character x :=
    (hXs b ⟨x, hSD x.property⟩).trans (hrho x).symm
  have hinflate (n : N) : chiN.character n = rho.character (pi n) :=
    (hchiN n).trans (hrho (pi n)).symm
  have hC (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n, rfl⟩
  obtain ⟨e, he, hSi, hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chiN rho hinflate S.subtype Subtype.val_injective j hj hjsurj
    hconj lift hlift X hXrho hC
  have hrange : S.subtype.range = S := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hS : S.map e.toMonoidHom = innerSubgroup chiN.automorphismStabilizer hC := by
    rw [← hrange]
    exact hSi
  have hXirr : Representation.IsIrreducible (X.realization.representation.comp S.subtype) := by
    letI := rho.irreducible
    apply MatchedTensorNormal.isIrreducible_of_character_eq rho.representation
      (X.realization.representation.comp S.subtype)
    funext x
    change rho.character x = X.realization.character (x : A)
    rw [Irr.realization_character]
    exact (hXrho x).symm
  let L := theta.realization.representation.comp (lowerMap D H S hSD)
  have hL : Representation.IsIrreducible L := by
    letI : Representation.IsIrreducible (L.comp iJ) := hJ
    exact WreathTensor.irreducible_of_comp L iJ
  have hYirr : Representation.IsIrreducible (Y.realization.representation.comp
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))) := by
    letI := hL
    apply MatchedTensorNormal.isIrreducible_of_character_eq L
      (Y.realization.representation.comp (Subgroup.inclusion inf_le_right))
    funext x
    change theta.realization.character (lowerMap D H S hSD x) = Y.realization.character _
    rw [Irr.realization_character, Irr.realization_character]
    exact (hY0 (lowerMap D H S hSD x)).symm
  have hThetaQ : theta.field = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 hDH theta ⊥ bot_le).mpr
    intro sigma
    ext m
    rw [Irr.galoisConjugate_apply, hcoeff, Irr.closureValue_coe]
  have hLowerQ : (originalLower S H Y hYirr).field = ⊥ := by
    apply le_antisymm ?_ bot_le
    change characterField (Y.realization.character ∘
      (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))) ≤ ⊥
    rw [Irr.realization_character]
    have hv : (Y : H → ℂ) ∘ (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H)) =
        (theta : D.subgroupOf H → ℂ) ∘ lowerMap D H S hSD := by
      funext x
      exact hY0 (lowerMap D H S hSD x)
    rw [hv, ← hThetaQ]
    exact characterField_comp_le (theta : D.subgroupOf H → ℂ) (lowerMap D H S hSD)
  have hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ a : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma X = X.twist (a.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hH sigma Y =
          Y.twist (a.comp ((QuotientGroup.mk' S).comp H.subtype)) := by
    intro sigma
    obtain ⟨delta, hdeltaY, hdeltaX⟩ := hreturns sigma
    let qSD : A ⧸ S →* A ⧸ D := QuotientGroup.map S D (MonoidHom.id A) hSD
    let a : A ⧸ S →* ℂˣ :=
      ((Units.map cyclotomicClosure.subtype.toMonoidHom).comp delta).comp qSD
    have ha : a.comp (QuotientGroup.mk' S) =
        (Units.map cyclotomicClosure.subtype.toMonoidHom).comp
          (delta.comp (QuotientGroup.mk' D)) := by ext x; rfl
    have haH : a.comp ((QuotientGroup.mk' S).comp H.subtype) =
        (Units.map cyclotomicClosure.subtype.toMonoidHom).comp
          (delta.comp ((QuotientGroup.mk' D).comp H.subtype)) := by ext x; rfl
    refine ⟨a, ?_, ?_⟩
    · rw [ha]
      exact ordinary_return (Xs b) hA sigma (delta.comp (QuotientGroup.mk' D)) (hdeltaX b)
    · rw [haH]
      exact ordinary_return Y0 hH sigma
        (delta.comp ((QuotientGroup.mk' D).comp H.subtype)) hdeltaY
  have hinnerX (n : N) : X (e.symm (innerMap chiN.automorphismStabilizer hC n)) =
      chiN.character n := by
    rw [hinner]
    exact (hXrho (pi n)).trans (hinflate n).symm
  have hfull := original_stabilizer_top pi hpi hker chiN j hjsurj lift hlift e he
  let eFull : A ≃* MulAut N := e.trans (fullGroupEquiv chiN hfull)
  have heFull (a : A) : eFull a = lift a := he a
  let XFull := (Xs b).pullback eFull.symm.toMonoidHom eFull.symm.surjective
  have hFullTrace (a : A) : XFull.character (lift a) = (Xs b).character a := by
    change (Xs b).character (eFull.symm (lift a)) = _
    rw [← heFull a, eFull.symm_apply_apply]
  refine ⟨Xs b,Y0,hY0,hXs b,hYirr,hLowerQ,?_,e,he,hfull,XFull,hFullTrace,?_⟩
  · intro sigma
    exact hReturn sigma
  · intro n
    have heInner : lift (pi n : S) = MulAut.conj n := by
      have hi : e (pi n : S) = innerMap chiN.automorphismStabilizer hC n := by
        change e (S.subtype (pi n)) = innerMap chiN.automorphismStabilizer hC n
        rw [← hinner n, e.apply_symm_apply]
      exact (he (pi n : S)).symm.trans (congrArg Subtype.val hi)
    rw [← heInner, hFullTrace]
    exact (hXrho (pi n)).trans (hinflate n).symm

end Feit.E6TwistedTwoOriginalWitnessR46
