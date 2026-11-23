import Feit.E7MixedPrescribedReturnsR49
import Feit.E7MixedScalarCoverMatchedR49
import Feit.E7MixedOriginalCommonModelR49
import Feit.E7MixedOriginalLowerCharacterR49

/-! Assemble the SAME upper coefficient representations and constructed
lower line into the actual finite-cover matched pair. The phase equation
is the native given-j output, not a cited return assumption. The common
quotient forces the lower cocycle, the normal line constructs beta, and
the prescribed X constructs both returns with a single quotient function.
Original carrier geometry and the preceding same-data constructors remain
separate inputs to this intermediate composition theorem. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedSameDataMatchedR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedOriginalReturnTraceR49
  CyclicNormExtensionReturns CentralCocycleExtension E7MixedUpperLinearizationR49

variable {D : Type} [Group D] [Finite D] {r : ℕ} [Nonempty (Fin r)]
  (S : Subgroup D) [S.Normal] (phiS : MulAut S)
  (R : Representation cyclotomicClosure D (Fin r→cyclotomicClosure))
  (U : Representation cyclotomicClosure (Ambient phiS) (Fin r→cyclotomicClosure))
  [IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype))]
  (hU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D))
  (chi : Irr D) (theta : Irr (normal phiS))
  (X : CharacterExtensions (normal phiS) theta)
  (hRtrace : ∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi d)
  (hUtrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=X.val x)
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure)
  (hchi : chi.field≤K) (htheta : theta.field≤K)
  (hA : BrauerRealisationInput (Ambient phiS))
  (f : ℕ) [NeZero f] (hf : 2∣f) (hperiod : orderOf phiS∣f)
  (act : Cf f→*MulAut D)

local instance : Finite (D ⋊[act] Cf f) :=
  Finite.of_equiv (D × Cf f) SemidirectProduct.equivProd.symm

variable
  (N : Subgroup (D ⋊[act] Cf f)) [N.Normal]
  (model : ((D ⋊[act] Cf f)⧸N) ≃* C2 × Cf f)
  (hfield : ∀ x : D ⋊[act] Cf f, (model (QuotientGroup.mk' N x)).2=x.right)
  (H : Subgroup (D ⋊[act] Cf f)) (hcover : N⊔H=⊤) (hproper : N⊓H<N)
  (hfaithful : Function.Injective (conjugationAction N))
  (quotient : H→*(Ambient phiS)⧸normal phiS)
  (hquotient : ∀ x : H, quotient x=
    (QuotientGroup.mk' (normal phiS) (generatorElement phiS))^x.val.right.toAdd.val)
  (iota : C2→*cyclotomicClosureˣ)
  (Q : H→cyclotomicClosureˣ) (hQ1 : Q 1=1)
  (hQmul : ∀ x y : H, Q x*Q y=iota
    (finiteCocycle (N.subgroupOf H) f hf
      (E7MixedOriginalCommonModelR49.lowerModel N H hcover f model)
      (QuotientGroup.mk' (N.subgroupOf H) x) (QuotientGroup.mk' (N.subgroupOf H) y))*Q (x*y))
  (line : N.subgroupOf H→*ℂˣ)
  (hline : ∀ n : N.subgroupOf H, (line n : ℂ)=((Q n.val : cyclotomicClosure) : ℂ))
  (hlinefield : characterField (fun n => (line n : ℂ))=K)
  (hphase : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
    ∀ x : H, Units.map sigma.val.toMonoidHom (Q x)=Q x*
      LinearCharacterGalois.closure (returnLine (normal phiS) theta X K hK htheta hA sigma)
        (quotient x))
variable
  (hP1 : upperMatrix f act (representationMatrixOver R)
    (representationMatrixOver U (generatorElement phiS)) 1=1)
  (hPmul : ∀ x y,
    upperMatrix f act (representationMatrixOver R) (representationMatrixOver U (generatorElement phiS)) x*
      upperMatrix f act (representationMatrixOver R) (representationMatrixOver U (generatorElement phiS)) y=scalar
    (iota (finiteCocycle N f hf model (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)))*
      upperMatrix f act (representationMatrixOver R) (representationMatrixOver U (generatorElement phiS)) (x*y))
  (rho : OrdinaryIrreducibleCharacter N)
  (hrho : ∀ n : N, ((Matrix.trace
    (upperMatrix f act (representationMatrixOver R) (representationMatrixOver U (generatorElement phiS)) n.val :
      Matrix (Fin r) (Fin r) cyclotomicClosure) :
    cyclotomicClosure) : ℂ)=rho.character n)

include hU hRtrace hUtrace hchi hperiod hfield hcover hproper hfaithful
  hquotient hQ1 hQmul hline hlinefield hphase hP1 hPmul hrho in
theorem same_data_finite_cover_matched :
    Nonempty (CyclotomicMatchedPairData
      (CentralCocycleExtension.normal N (finiteCocycle N f hf model))
      (lower N (finiteCocycle N f hf model) H)
      (CocycleCoverGeometryR2.normalCharacter N (finiteCocycle N f hf model) rho)
      (conjugationImage (CentralCocycleExtension.normal N (finiteCocycle N f hf model)))) := by
  obtain ⟨beta,hbeta,hbetafield,hbetadegree⟩ :=
    E7MixedOriginalLowerCharacterR49.exists_original_lower_character N H line Q hline K hlinefield
  have hQcommon := E7MixedOriginalCommonModelR49.original_lower_factor_on_common_quotient
    N H hcover f model hf signGenerator signGenerator_square iota Q hQmul
  have hreturns := E7MixedPrescribedReturnsR49.same_prescribed_returns
    S phiS R U hU chi theta X hRtrace hUtrace K hK hchi htheta hA
    f hperiod act N model hfield H quotient hquotient Q hphase
  exact E7MixedScalarCoverMatchedR49.same_finite_cover_matched
    N f hf model iota H hcover hproper hfaithful
    (upperMatrix f act (representationMatrixOver R) (representationMatrixOver U (generatorElement phiS)))
    Q hP1 hQ1 hPmul hQcommon
    rho beta hrho (fun x => (hbeta x).symm) K hK hbetafield hreturns

set_option pp.maxSteps 20000 in
#check same_data_finite_cover_matched
end Feit.E7MixedSameDataMatchedR49
