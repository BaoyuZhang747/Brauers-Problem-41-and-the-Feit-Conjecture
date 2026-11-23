import Feit.E7MixedGivenUpperR49
import Feit.E7MixedOriginalNormalCoordinatesR49
import Feit.E7MixedSameDataMatchedR49

/-! Generic given-rho/chi/X finite-cover consumer. Select the coefficient
R/U and P internally once; use the SAME actual original lower package and
phase outputs. The quotient model and normal character are canonical.
The lower construction and geometric source instantiation remain preceding
native tasks, not new cited matched-pair/field/return premises. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedGivenMatchedR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedUpperLinearizationR49
  E7MixedOriginalNormalCoordinatesR49 CyclicNormExtensionReturns

variable {D : Type} [Group D] [Fintype D]
  (S : Subgroup D) [S.Normal] (eD : D⧸S ≃* C2)
  (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter D)
  (hchi : ∀ n : S, chi.character (n : D)=rho.character n)
  (phiS : MulAut S)
  (X : CharacterExtensions (normal phiS) (normalCharacter phiS (Irr.ofOrdinary rho)))
  (lambda : D⧸S →* ℂˣ) (hlambda : lambda≠1)
  (f : ℕ) [NeZero f] (hf : 2∣f) (act : Cf f→*MulAut D)
  (hstable : ∀ c, S.map (act c).toMonoidHom=S)
  (hphi : ∀ n : S, act (fieldGenerator f) (n : D)=(phiS n : D))
  (hperiod : orderOf phiS∣f)
  (hexchange : ∀ d : D, chi.character (act (fieldGenerator f) d)=
    (lambda (QuotientGroup.mk' S d) : ℂ)*chi.character d)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (hN : N=S.map (SemidirectProduct.inl : D→*D ⋊[act] Cf f))
  (hD : BrauerRealisationInput D) (hA : BrauerRealisationInput (Ambient phiS))
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure)
  (hchiK : (Irr.ofOrdinary chi).field≤K)
  (htheta : (normalCharacter phiS (Irr.ofOrdinary rho)).field≤K)

local instance : Finite (D ⋊[act] Cf f) :=
  Finite.of_equiv (D × Cf f) SemidirectProduct.equivProd.symm

variable
  (H : Subgroup (D ⋊[act] Cf f)) (hcover : N⊔H=⊤) (hproper : N⊓H<N)
  (hfaithful : Function.Injective (conjugationAction N))
  (quotient : H→*(Ambient phiS)⧸normal phiS)
  (hquotient : ∀ x : H, quotient x=
    (QuotientGroup.mk' (normal phiS) (generatorElement phiS))^x.val.right.toAdd.val)
  (Q : H→cyclotomicClosureˣ) (hQ1 : Q 1=1)
  (hQmul : ∀ x y : H, Q x*Q y=signHom (-1 : cyclotomicClosureˣ) (by simp)
    (finiteCocycle (N.subgroupOf H) f hf
      (E7MixedOriginalCommonModelR49.lowerModel N H hcover f
        (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN))
      (QuotientGroup.mk' (N.subgroupOf H) x) (QuotientGroup.mk' (N.subgroupOf H) y))*Q (x*y))
  (line : N.subgroupOf H→*ℂˣ)
  (hline : ∀ n : N.subgroupOf H, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ))
  (hlinefield : characterField (fun n => (line n : ℂ))=K)
  (hphase : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=Q x*
      LinearCharacterGalois.closure
        (returnLine (normal phiS) (normalCharacter phiS (Irr.ofOrdinary rho))
          X K hK htheta hA sigma) (quotient x))

include hchi hlambda hphi hperiod hexchange hD hA hchiK htheta
  hcover hproper hfaithful hquotient hQ1 hQmul hline hlinefield hphase in
theorem given_characters_finite_cover_matched :
    let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
    let alpha := finiteCocycle N f hf model
    Nonempty (CyclotomicMatchedPairData
      (CentralCocycleExtension.normal N alpha)
      (CentralCocycleExtension.lower N alpha H)
      (CocycleCoverGeometryR2.normalCharacter N alpha (originalNormalCharacter S f act N hN rho))
      (conjugationImage (CentralCocycleExtension.normal N alpha))) ∧
    ((conjugationImage (CentralCocycleExtension.normal N alpha)).map
      (MulAut.congr (CentralCocycleExtension.normalEquiv N alpha).symm).toMonoidHom).map
        (MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom=
          originalImage S f act N hN := by
  classical
  letI : Nonempty (Fin chi.degree) := ⟨⟨0,chi.degree_pos⟩⟩
  obtain ⟨R,U,hR,hUX,hU,hRirr,hP1,hPmul,hPtrace⟩ :=
    E7MixedGivenUpperR49.exists_given_upper_data S eD rho chi hchi phiS X lambda hlambda
      f hf act hstable hphi hperiod hexchange N hN hD hA
  letI := hRirr
  let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
  let P := upperMatrix f act (representationMatrixOver R)
    (representationMatrixOver U (generatorElement phiS))
  have hfield (a : D ⋊[act] Cf f) : (model (QuotientGroup.mk' N a)).2=a.right := by
    rw [E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk]
  have htrace := original_normal_matrix_trace S f act N hN P rho hPtrace
  refine ⟨?_,transported_cover_action_image S f act N hN (finiteCocycle N f hf model)⟩
  exact E7MixedSameDataMatchedR49.same_data_finite_cover_matched
    S phiS R U hU (Irr.ofOrdinary chi) (normalCharacter phiS (Irr.ofOrdinary rho)) X
    hR hUX K hK hchiK htheta hA f hf hperiod act N model hfield
    H hcover hproper hfaithful quotient hquotient (signHom (-1 : cyclotomicClosureˣ) (by simp))
    Q hQ1 hQmul line hline hlinefield hphase hP1 hPmul
    (originalNormalCharacter S f act N hN rho) htrace

set_option pp.maxSteps 20000 in
#check given_characters_finite_cover_matched
end Feit.E7MixedGivenMatchedR49
