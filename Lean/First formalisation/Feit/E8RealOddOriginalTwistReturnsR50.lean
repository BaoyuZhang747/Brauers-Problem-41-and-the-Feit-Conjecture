import Feit.E8RealOddOriginalPairOrbitsR50
import Feit.E8RealOddOriginalInducedReturnsR50

/-! Actual cyclotomic coefficients and the SAME lower induced character.
The coefficient action is used only on cyclotomic character values, with
no extension to all complex numbers. The label equalities consumed by the
last theorem are the native sameLabel equivariance outputs; the primitive
linear-character equations are the original central-duality dictionary. -/

noncomputable section
namespace Feit.E8RealOddOriginalTwistReturnsR50
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalPairOrbitsR50

section LabelCoefficients
variable {Cplus Cminus B : Type*}
  [Group Cplus] [Group Cminus] [Group B] [Finite Cplus] [Finite Cminus]
  (D : Source Cplus Cminus B)

theorem sameLabel_closure_trace (u : D.plus) (x : B) :
    (sameLabel D u).val.closureValue (D.piMinus x) =
      u.val.closureValue (D.piPlus x) := by
  apply Subtype.ext
  simpa only [Irr.closureValue_coe] using sameLabel_trace D u x

theorem original_cyclotomic_equivariant
    (hPlusBrauer : BrauerRealisationInput Cplus)
    (hMinusBrauer : BrauerRealisationInput Cminus)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (aPlus : D.plus → D.plus) (aMinus : D.minus → D.minus)
    (hPlus : ∀ u, (aPlus u).val = Irr.galoisConjugate hPlusBrauer sigma u.val)
    (hMinus : ∀ u, (aMinus u).val = Irr.galoisConjugate hMinusBrauer sigma u.val)
    (u : D.plus) : sameLabel D (aPlus u) = aMinus (sameLabel D u) := by
  apply D.eMinus.injective
  apply Subtype.ext
  apply Irr.ext
  intro x
  rw [D.minus_value, D.minus_value, sameLabel_trace, hPlus, hMinus]
  rw [Irr.galoisConjugate_apply, Irr.galoisConjugate_apply, sameLabel_closure_trace]

end LabelCoefficients

section LowerReturn
variable {M Cplus B T : Type*} [Group M] [Finite M]
  [Group Cplus] [Group B]
  (C : Subgroup M) [C.Normal]
  (D : Source Cplus C B) (S : CentralSeries D T)
  (beta : OrdinaryIrreducibleCharacter C) (lambda : OrdinaryIrreducibleCharacter M)
  (hInd : lambda.character = inducedCharacterFunction C beta.character)
  (hBrauer : BrauerRealisationInput C)
  (phi : MulAut M) (hstable : ∀ x : M, phi x ∈ C ↔ x ∈ C)
  (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (s tSigma tField : T) (u uSigma uField : D.plus)
  (move : M → T → T) (act : M → D.minus → D.minus)
  (hbeta : Irr.ofOrdinary beta = (sameLabel D u).val.twist (S.epsilon s))
  (hSigmaLabel : (sameLabel D uSigma).val =
    Irr.galoisConjugate hBrauer sigma (sameLabel D u).val)
  (hFieldLabel : (sameLabel D uField).val =
    Irr.domainConjugate (InductionTransport.subgroupEquiv phi C C hstable)
      (sameLabel D u).val)
  (hAct : ∀ b v, (act b v).val =
    Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b) v.val)
  (hCoeffLine : LinearCharacterGalois.coefficient sigma (S.epsilon s) = S.epsilon tSigma)
  (hFieldLine : (S.epsilon s).comp
    (InductionTransport.subgroupEquiv phi C C hstable).toMonoidHom = S.epsilon tField)
  (hConjLine : ∀ b t, (S.epsilon t).comp
    (NormalInductionCriterion.normalConjugation C b).toMonoidHom = S.epsilon (move b t))

include hInd hBrauer hbeta hSigmaLabel hFieldLabel hAct hCoeffLine hFieldLine hConjLine in
theorem original_lower_pair_return :
    (∀ g, sigma (lambda.closureCharacter g) = lambda.closureCharacter (phi g)) ↔
      ∃ b : M,
        (sameLabel D uSigma).val.twist (S.epsilon tSigma) =
          (act b (sameLabel D uField)).val.twist (S.epsilon (move b tField)) := by
  rw [E8RealOddOriginalInducedReturnsR50.original_induced_combined_return
    C beta lambda hInd hBrauer phi hstable sigma]
  apply exists_congr
  intro b
  have hclosure (c : C) : (Irr.ofOrdinary beta).closureValue c =
      beta.closureCharacter c := by
    apply Subtype.ext
    rw [Irr.closureValue_coe]
    rfl
  have hreturn :
      (∀ c : C, sigma (beta.closureCharacter c) = beta.closureCharacter
        (InductionTransport.subgroupEquiv phi C C hstable
          (NormalInductionCriterion.normalConjugation C b c))) ↔
      Irr.galoisConjugate hBrauer sigma (Irr.ofOrdinary beta) =
        Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b)
          (Irr.domainConjugate (InductionTransport.subgroupEquiv phi C C hstable)
            (Irr.ofOrdinary beta)) := by
    constructor
    · intro h
      apply Irr.ext
      intro c
      rw [Irr.galoisConjugate_apply, Irr.domainConjugate_apply,
        Irr.domainConjugate_apply, hclosure]
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h c)
    · intro h c
      apply Subtype.ext
      rw [OrdinaryIrreducibleCharacter.closureCharacter_coe]
      have hv := congrArg (fun chi : Irr C => chi c) h
      simpa only [Irr.galoisConjugate_apply, Irr.domainConjugate_apply, hclosure,
        Irr.coe_ofOrdinary] using hv
  rw [hreturn, hbeta, LinearCharacterGalois.galoisConjugate_twist,
    hCoeffLine, ← hSigmaLabel, LinearCharacterGalois.domainConjugate_twist,
    hFieldLine, ← hFieldLabel, LinearCharacterGalois.domainConjugate_twist,
    hConjLine, ← hAct]

end LowerReturn

set_option pp.maxSteps 20000 in
#check sameLabel_closure_trace
set_option pp.maxSteps 20000 in
#check original_cyclotomic_equivariant
set_option pp.maxSteps 20000 in
#check original_lower_pair_return

end Feit.E8RealOddOriginalTwistReturnsR50
