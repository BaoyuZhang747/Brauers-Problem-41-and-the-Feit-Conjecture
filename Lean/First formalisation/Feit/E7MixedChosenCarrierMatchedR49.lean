import Feit.E7MixedGivenMatchedR49
import Feit.E7MixedOriginalCarrierLowerR49
import Feit.E7MixedOriginalReturnQuotientR49
import Feit.E7MixedOriginalPhaseBeforeCarrierR49

/-! Chosen-phase original carrier composition. The SAME j and its universal
native return theorem precede the Lang carrier parameters. Q and its normal
line/field are constructed internally from that carrier, and the return
quotient is the literal field-coordinate quotient. No Q, field conclusion
or per-carrier return is an independent input. Original finite Lang/root
geometry still supplies the raw carrier parameters in the final caller. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedChosenCarrierMatchedR49
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
  E7MixedQuotientCocycleR48 E7MixedUpperLinearizationR49 E7MixedUpperProjectiveR49
  E7MixedOriginalNormalCoordinatesR49 CyclicNormExtensionReturns
  E7MixedOriginalClosureRootsR49 E7MixedOriginalReturnQuotientR49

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

  (p nB a m : ℕ) [NeZero p] [NeZero nB] [NeZero (2*(p-1))]
  (j : Fin (2^a))
  (hK : cyclotomicField (nB*p)≤cyclotomicClosure)
  (hchiK : (Irr.ofOrdinary chi).field≤cyclotomicField (nB*p))
  (htheta : (normalCharacter phiS (Irr.ofOrdinary rho)).field≤cyclotomicField (nB*p))
  (hreturn : ∀ {H0 : Type} [Group H0],
    ∀ (c0 u0 d0 h0 : H0) (quotient : H0→*(Ambient phiS)⧸normal phiS),
      quotient c0=1 → quotient u0=1 → quotient d0=1 →
      quotient h0=QuotientGroup.mk' (normal phiS) (generatorElement phiS) →
      (∀ x : H0, ∃ r t v k : ℕ, x=(c0^r*u0^t*d0^v)*h0^k) →
    ∀ (zeta xi eta : cyclotomicClosureˣ), zeta^nB=1 → xi^p=1 → eta^nB=1 →
    ∀ Q : H0→cyclotomicClosureˣ,
      (∀ r t v k : ℕ, Q ((c0^r*u0^t*d0^v)*h0^k)=
        zeta^r*xi^t*eta^v*(root (nB*2^a)^j.val)^k) →
    ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ x : H0, Units.map sigma.val.toMonoidHom (Q x)=Q x*
      LinearCharacterGalois.closure
        (returnLine (normal phiS) (normalCharacter phiS (Irr.ofOrdinary rho))
          X (cyclotomicField (nB*p)) hK htheta hA sigma) (quotient x))

local instance : Finite (D ⋊[act] Cf f) :=
  Finite.of_equiv (D × Cf f) SemidirectProduct.equivProd.symm

variable {C V T : Type} [Group C] [Group V] [Group T]
  (D0 B : Subgroup (D ⋊[act] Cf f)) [D0.Normal]
  (h : D ⋊[act] Cf f) (hSD : N≤D0) (hBD : B≤D0)
  (hn : h∈Subgroup.normalizer (B : Set (D ⋊[act] Cf f)))
  (hcarrierperiod : CyclicNormCarrier.period D0 h=f)
  (hcover : N⊔CyclicNormCarrier.carrier B h=⊤)
  (hproper : N⊓CyclicNormCarrier.carrier B h<N)
  (hfaithful : Function.Injective (conjugationAction N))
  (hBfield : ∀ b : B,
    (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N b.val)).2=1)
  (hhfield :
    (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N h)).2=fieldGenerator f)
  (hhdiagonal :
    (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N h)).1=1)
  (L : Subgroup B) (c u delta : B) (hcL : c∈L) (huL : u∈L)
  (hLfix : ∀ l : L, h*l.val.val*h⁻¹=l.val.val)
  (hLdiagonal : ∀ l : L,
    (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N l.val.val)).1=1)
  (hdeltaDiagonal :
    (E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
      (QuotientGroup.mk' N delta.val)).1=signGenerator)
  (hp : 1<p) (hfvalue : f=2^a*m) (hcoprime : nB.Coprime p)
  (hdelta : h*delta.val*h⁻¹=delta.val^p)
  (e : B ≃* C × (V × T)) (c0 : C) (u0 : V) (d0 : T)
  (hc : e c=(c0,1,1)) (hu : e u=(1,u0,1)) (hd : e delta=(1,1,d0))
  (hcgen : ∀ x : C, x∈Subgroup.zpowers c0)
  (hugen : ∀ x : V, x∈Subgroup.zpowers u0)
  (hdgen : ∀ x : T, x∈Subgroup.zpowers d0)
  (hcorder : orderOf c0=nB) (huorder : orderOf u0=p)
  (hetad : 2*(p-1)∣orderOf d0) (hetaB : 2*(p-1)∣nB)
  (hpower : h^f=c.val^(m*j.val)) (hcN : c.val∈N) (huN : u.val∈N)
  (hbasewords : ∀ b : B, ∃ r t v : ℕ, b=c^r*u^t*delta^v)

include hchi hlambda hphi hperiod hexchange hD hA hchiK htheta hreturn
  hSD hBD hn hcarrierperiod hcover hproper hfaithful hBfield hhfield hhdiagonal
  hcL huL hLfix hLdiagonal hdeltaDiagonal hp hfvalue hcoprime hdelta
  hc hu hd hcgen hugen hdgen hcorder huorder hetad hetaB hpower hcN huN hbasewords in
theorem chosen_carrier_finite_cover_matched :
    let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
    let alpha := finiteCocycle N f hf model
    Nonempty (CyclotomicMatchedPairData
      (CentralCocycleExtension.normal N alpha)
      (CentralCocycleExtension.lower N alpha (CyclicNormCarrier.carrier B h))
      (CocycleCoverGeometryR2.normalCharacter N alpha (originalNormalCharacter S f act N hN rho))
      (conjugationImage (CentralCocycleExtension.normal N alpha))) ∧
    ((conjugationImage (CentralCocycleExtension.normal N alpha)).map
      (MulAut.congr (CentralCocycleExtension.normalEquiv N alpha).symm).toMonoidHom).map
        (MulAut.congr (originalNormalEquiv S f act N hN).symm).toMonoidHom=
          originalImage S f act N hN := by
  classical
  let model := E7MixedOriginalQuotientModelR49.originalQuotientEquiv S eD f act hstable N hN
  let H := CyclicNormCarrier.carrier B h
  let lift := (Subgroup.subgroupOfEquivOfLe (CyclicNormCarrier.le_carrier B h)).symm
  let iota := signHom (-1 : cyclotomicClosureˣ) (by simp)
  have hiota : iota signGenerator=-1 := by
    simpa only [iota,signGenerator,pow_one,Nat.cast_one] using
      (signHom_nat (-1 : cyclotomicClosureˣ) (by simp) 1)
  obtain ⟨Q,Y,line,hQ1,hQmul,hmono,hY,hline,hlinefield⟩ :=
    E7MixedOriginalCarrierLowerR49.exists_original_carrier_lower
      N D0 B h hSD hBD hn f hf hcarrierperiod model hcover hBfield hhfield hhdiagonal
      L c u delta hcL huL hLfix hLdiagonal hdeltaDiagonal p nB a m j.val hp hfvalue
      hcoprime hdelta e c0 u0 d0 hc hu hd hcgen hugen hdgen hcorder huorder hetad hetaB
      iota hiota hpower hcN huN hbasewords
  let quotient := returnQuotient phiS f hperiod act H
  have hBzero (b : B) : b.val.right=1 := by
    have hb := hBfield b
    rw [E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk] at hb
    exact hb
  have hqc : quotient (lift c).val=1 :=
    returnQuotient_base phiS f hperiod act H (lift c).val (hBzero c)
  have hqu : quotient (lift u).val=1 :=
    returnQuotient_base phiS f hperiod act H (lift u).val (hBzero u)
  have hqd : quotient (lift delta).val=1 :=
    returnQuotient_base phiS f hperiod act H (lift delta).val (hBzero delta)
  have hh : h.right=fieldGenerator f := by
    have hh' := hhfield
    rw [E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk] at hh'
    exact hh'
  have hqh : quotient (CyclicNormCarrier.generator B h)=
      QuotientGroup.mk' (normal phiS) (generatorElement phiS) :=
    returnQuotient_field phiS f hperiod act H (CyclicNormCarrier.generator B h) hh
  have hwords : ∀ x : H, ∃ r t v k : ℕ,
      x=((lift c).val^r*(lift u).val^t*(lift delta).val^v)*(CyclicNormCarrier.generator B h)^k := by
    intro x
    obtain ⟨r,t,v,k,hx⟩ :=
      E7MixedOriginalCarrierGeometryR49.original_monomial_words B c u delta h hn hbasewords x
    exact ⟨r,t,v,k,Subtype.ext hx⟩
  have hphase := hreturn (lift c).val (lift u).val (lift delta).val
    (CyclicNormCarrier.generator B h) quotient hqc hqu hqd hqh hwords
    (root nB) (root p) (root (2*(p-1)))
    ((root_primitive nB).pow_eq_one) ((root_primitive p).pow_eq_one)
    (root_period _ _ hetaB) Q hmono
  exact E7MixedGivenMatchedR49.given_characters_finite_cover_matched
    S eD rho chi hchi phiS X lambda hlambda f hf act hstable hphi hperiod hexchange
    N hN hD hA (cyclotomicField (nB*p)) hK hchiK htheta
    H hcover hproper hfaithful quotient (returnQuotient_value phiS f hperiod act H)
    Q hQ1 hQmul line hline hlinefield hphase

set_option pp.maxSteps 20000 in
#check chosen_carrier_finite_cover_matched
end Feit.E7MixedChosenCarrierMatchedR49
