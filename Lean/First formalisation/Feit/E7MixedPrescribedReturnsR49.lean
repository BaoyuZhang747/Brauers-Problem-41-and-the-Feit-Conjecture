import Feit.E7MixedOriginalGaloisR49


/-! Preserve the phase chosen from X BEFORE constructing the original
Lang carrier H(j). The lower phase equation is the exact intermediate output
of ROOT's given-j native phase theorem. It uses the SAME returnLine X; the
common quotient return and upper conjugator are then derived internally.
No new cited return input or independent phase/line choice is introduced. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedPrescribedReturnsR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedOriginalReturnTraceR49
  CyclicNormExtensionReturns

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
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure)
  (hchi : chi.field≤K) (htheta : theta.field≤K)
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
  (Q : H → cyclotomicClosureˣ)
  (hphase : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=Q x*
      LinearCharacterGalois.closure (returnLine (normal phiS) theta X K hK htheta hA sigma)
        (quotient x))

include hU hRtrace hUtrace hchi hperiod hfield hquotient hphase in
theorem same_prescribed_returns
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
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
  obtain ⟨nu,A,hnuN,hnu,hP⟩ := E7MixedOriginalGaloisR49.original_selected_upper_return
    S phiS R U hU chi theta X hRtrace hUtrace K hK hchi htheta hA
    sigma f hperiod act
  let ell := LinearCharacterGalois.closure
    (returnLine (normal phiS) theta X K hK htheta hA sigma)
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
    have hq := hphase sigma x
    change Units.map sigma.val.toMonoidHom (Q x)=Q x*ell (quotient x) at hq
    rw [he] at hq
    have hq' := hq.trans (mul_comm (Q x) (v (QuotientGroup.mk' N x.val)))
    rw [coefficient_scalar]
    change scalar (Units.map sigma.val.toMonoidHom (Q x))=_
    rw [hq',map_mul]

set_option pp.maxSteps 20000 in
#check same_prescribed_returns
end Feit.E7MixedPrescribedReturnsR49
