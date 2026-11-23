import Feit.E7MixedOriginalGaloisR49
import Feit.E7MixedOriginalPhaseReturnsR49

/-! One selected phase gives common returns for the SAME original upper P
and lower Q. The lower quotient is identified with the field coordinate of
the same original finite quotient model. The phase is chosen from the
prescribed X by the retained norm theorem; no independent return character
or common-return conclusion is an input. Original R/U traces, quotient
coordinates and lower monomial values remain literal intermediate data. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedSameXReturnsR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedOriginalReturnTraceR49
  CyclicNormReturnExponent CyclicNormExtensionReturns

variable {D : Type} [Group D] [Finite D] {r : ℕ} [Nonempty (Fin r)]
  (S : Subgroup D) [S.Normal] (phiS : MulAut S)
  (R : Representation cyclotomicClosure D (Fin r → cyclotomicClosure))
  (U : Representation cyclotomicClosure (Ambient phiS) (Fin r → cyclotomicClosure))
  [IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype))]
  (hU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D))
  (chi : Irr D) (theta : Irr (normal phiS))
  (X : CharacterExtensions (normal phiS) theta)
  (hRtrace : ∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi d)
  (hUtrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=X.val x)
  (hA : BrauerRealisationInput (Ambient phiS))
  (f : ℕ) [NeZero f] (hperiod : orderOf phiS ∣ f)
  (act : Cf f →* MulAut D)
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (model : ((D ⋊[act] Cf f) ⧸ N) ≃* C2 × Cf f)
  (hfield : ∀ x : D ⋊[act] Cf f, (model (QuotientGroup.mk' N x)).2=x.right)
  (H : Subgroup (D ⋊[act] Cf f))
  (quotient : H →* (Ambient phiS) ⧸ normal phiS)
  (hquotient : ∀ x : H, quotient x=
    (QuotientGroup.mk' (normal phiS) (generatorElement phiS))^x.val.right.toAdd.val)
  (a B p : ℕ) [NeZero B] [NeZero p]
  {z : cyclotomicClosure} (hz : IsPrimitiveRoot z (B*2^a))
  (hgen : ∀ q : (Ambient phiS)⧸normal phiS,
    q∈Subgroup.zpowers (QuotientGroup.mk' (normal phiS) (generatorElement phiS)))
  (m : ℕ) (hcard : Nat.card ((Ambient phiS)⧸normal phiS)=2^a*m)
  (hfour : 4∣B) (hp : Odd p) (hBp : B.Coprime p)
  (hchi : chi.field≤cyclotomicField (B*p))
  (htheta : theta.field≤cyclotomicField (B*p))
  (hX : X.val.field≤cyclotomicField (B*2^a*p))
  (hvalues : ∀ b : (normal phiS⊔Subgroup.zpowers ((generatorElement phiS)^(2^a)) :
    Subgroup (Ambient phiS)), X (b : Ambient phiS)∈cyclotomicField (B*p))
  (c u d h : H)
  (hqc : quotient c=1) (hqu : quotient u=1) (hqd : quotient d=1)
  (hqh : quotient h=QuotientGroup.mk' (normal phiS) (generatorElement phiS))
  (hwords : ∀ x : H, ∃ i t v k : ℕ, x=(c^i*u^t*d^v)*h^k)
  (zeta xi eta : cyclotomicClosureˣ)
  (hzeta : zeta^B=1) (hxi : xi^p=1) (heta : eta^B=1)

include hU hRtrace hUtrace hperiod hfield hquotient hgen hcard hfour hp hBp
  hchi htheta hA hX hvalues hqc hqu hqd hqh hwords hzeta hxi heta in
theorem exists_same_original_returns :
    ∃ j : Fin (2^a), ∀ Q : H → cyclotomicClosureˣ,
      (∀ i t v k : ℕ, Q ((c^i*u^t*d^v)*h^k)=
        zeta^i*xi^t*eta^v*(rootUnit a hz^j.val)^k) →
      ∀ sigma : (IntermediateField.restrict
        ((CyclicNormGeneratorLift.base_le a (B:=B) (p:=p)).trans
          (CyclicNormGeneratorLift.ambient_le a))).fixingSubgroup,
      ∃ (v : ((D ⋊[act] Cf f) ⧸ N) → cyclotomicClosureˣ)
        (A : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ),
        (∀ x : D ⋊[act] Cf f,
          A * coefficient sigma.val.toRingEquiv (upperMatrix f act (representationMatrixOver R)
            (representationMatrixOver U (generatorElement phiS)) x)=
          scalar (v (QuotientGroup.mk' N x)) *
            upperMatrix f act (representationMatrixOver R)
              (representationMatrixOver U (generatorElement phiS)) x * A) ∧
        (∀ x : H, coefficient sigma.val.toRingEquiv (scalar (ι := Fin 1) (Q x))=
          scalar (v (QuotientGroup.mk' N x.val))*scalar (ι := Fin 1) (Q x)) := by
  obtain ⟨j,hphase⟩ := E7MixedOriginalPhaseReturnsR49.exists_original_phase_returns
    a B p hz (normal phiS) theta X hA (generatorElement phiS) hgen m hcard
    hfour hp hBp htheta hX hvalues c u d h quotient hqc hqu hqd hqh
    hwords zeta xi eta hzeta hxi heta
  refine ⟨j,?_⟩
  intro Q hQ sigma
  let hK := (CyclicNormGeneratorLift.base_le a (B:=B) (p:=p)).trans
    (CyclicNormGeneratorLift.ambient_le a)
  obtain ⟨nu,A,hnuN,hnu,hP⟩ := E7MixedOriginalGaloisR49.original_selected_upper_return
    S phiS R U hU chi theta X hRtrace hUtrace (cyclotomicField (B*p)) hK hchi htheta hA
    sigma f hperiod act
  let ell := LinearCharacterGalois.closure
    (returnLine (normal phiS) theta X (cyclotomicField (B*p)) hK htheta hA sigma)
  let t := ell (QuotientGroup.mk' (normal phiS) (generatorElement phiS))
  let v : ((D ⋊[act] Cf f) ⧸ N) → cyclotomicClosureˣ :=
    fun q => t^(model q).2.toAdd.val
  have hv (x : D ⋊[act] Cf f) : nu x=v (QuotientGroup.mk' N x) := by
    rw [hnu]
    simp only [v,hfield]
    rfl
  refine ⟨v,A⁻¹,?_,?_⟩
  · intro x
    rw [hP,hv]
    change A⁻¹*(scalar (v (QuotientGroup.mk' N x))*(A*_ * A⁻¹))=_
    rw [←mul_assoc,←(scalar_commute (v (QuotientGroup.mk' N x)) A⁻¹).eq]
    simp only [mul_assoc,inv_mul_cancel_left]
  · intro x
    have he : ell (quotient x)=v (QuotientGroup.mk' N x.val) := by
      rw [hquotient,map_pow]
      simp only [v,hfield]
      rfl
    have hq := hphase Q hQ sigma x
    change Units.map sigma.val.toMonoidHom (Q x)=Q x*ell (quotient x) at hq
    rw [he] at hq
    have hq' := hq.trans (mul_comm (Q x) (v (QuotientGroup.mk' N x.val)))
    rw [coefficient_scalar]
    change scalar (Units.map sigma.val.toMonoidHom (Q x))=_
    rw [hq',map_mul]

set_option pp.maxSteps 20000 in
#check exists_same_original_returns
end Feit.E7MixedSameXReturnsR49
