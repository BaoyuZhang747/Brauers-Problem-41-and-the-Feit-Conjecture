import Feit.E8RealOddOriginalTwistReturnsR50

/-! The original upper and lower return comparison on the SAME characters.
The upper input is the universal rational-pair dictionary of the canonical
Digne--Michel Jordan family and its actual coefficient/field covariance.
The lower input uses the central-duality line equations, and the same-label
equivariance already constructed on the common factor graph. No equality
of upper/lower returns is a source input. All characters and labels are
fixed before the matching normalizer witnesses are selected. -/

noncomputable section
namespace Feit.E8RealOddOriginalReturnComparisonR50
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalPairOrbitsR50

section Upper
variable {G Cplus Cminus B T P : Type*}
  [Group G] [Finite G] [Group Cplus] [Group Cminus] [Group B]
  (D : Source Cplus Cminus B)
  (movePlus : P → T → T) (actPlus : P → D.plus → D.plus)

/-- Universal canonical Jordan pair classification on the original common
centralizer stratum. The actual identification of rational conjugators
with this normalizer uses equality of the centralizers of coprime powers.
This is not an HC-compatible replacement of the canonical family. -/
structure JordanSource where
  character : T → D.plus → Irr G
  orbit : ∀ t t' u u', character t u = character t' u' ↔
    ∃ a : P, t = movePlus a t' ∧ u = actPlus a u'

variable (J : JordanSource D movePlus actPlus)
  (chi : OrdinaryIrreducibleCharacter G) (hBrauer : BrauerRealisationInput G)
  (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (phi : MulAut G)
  (s tSigma tField : T) (u uSigma uField : D.plus)
  (hchi : Irr.ofOrdinary chi = J.character s u)
  (hCoefficient : Irr.galoisConjugate hBrauer sigma (J.character s u) =
    J.character tSigma uSigma)
  (hField : Irr.domainConjugate phi (J.character s u) = J.character tField uField)

include hchi hCoefficient hField in
theorem original_upper_pair_return :
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter (phi g)) ↔
      ∃ a : P, tSigma = movePlus a tField ∧ uSigma = actPlus a uField := by
  have hclosure (g : G) : (Irr.ofOrdinary chi).closureValue g =
      chi.closureCharacter g := by
    apply Subtype.ext
    rw [Irr.closureValue_coe]
    rfl
  have hreturn :
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter (phi g)) ↔
      Irr.galoisConjugate hBrauer sigma (Irr.ofOrdinary chi) =
        Irr.domainConjugate phi (Irr.ofOrdinary chi) := by
    constructor
    · intro h
      apply Irr.ext
      intro g
      rw [Irr.galoisConjugate_apply, Irr.domainConjugate_apply, hclosure]
      exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h g)
    · intro h g
      apply Subtype.ext
      rw [OrdinaryIrreducibleCharacter.closureCharacter_coe]
      have hv := congrArg (fun psi : Irr G => psi g) h
      simpa only [Irr.galoisConjugate_apply, Irr.domainConjugate_apply, hclosure,
        Irr.coe_ofOrdinary] using hv
  rw [hreturn, hchi, hCoefficient, hField]
  exact J.orbit tSigma tField uSigma uField

end Upper

section Comparison
variable {G M Cplus B T P A : Type*}
  [Group G] [Finite G] [Group M] [Finite M] [Group Cplus] [Group B]
  (C : Subgroup M) [C.Normal]
  (D : Source Cplus C B) (S : CentralSeries D T)
  (qPlus : P → A) (qMinus : M → A)
  (hqPlus : Function.Surjective qPlus) (hqMinus : Function.Surjective qMinus)
  (movePlus : P → T → T) (moveMinus : M → T → T)
  (actPlus : P → D.plus → D.plus) (actMinus : M → D.minus → D.minus)
  (hmove : ∀ a b, qPlus a = qMinus b → ∀ t, movePlus a t = moveMinus b t)
  (reindex : ∀ a b, qPlus a = qMinus b → B → B)
  (hPlus : ∀ a b h v x,
    (actPlus a v).val (D.piPlus x) = v.val (D.piPlus (reindex a b h x)))
  (hMinus : ∀ a b h v x,
    (actMinus b v).val (D.piMinus x) = v.val (D.piMinus (reindex a b h x)))
  (J : JordanSource (G := G) D movePlus actPlus)
  (chi : OrdinaryIrreducibleCharacter G)
  (beta : OrdinaryIrreducibleCharacter C) (lambda : OrdinaryIrreducibleCharacter M)
  (hInd : lambda.character = inducedCharacterFunction C beta.character)
  (hUpperBrauer : BrauerRealisationInput G) (hLowerBrauer : BrauerRealisationInput C)
  (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (phiUpper : MulAut G) (phiLower : MulAut M)
  (hstable : ∀ x : M, phiLower x ∈ C ↔ x ∈ C)
  (s tSigma tField : T) (u uSigma uField : D.plus)
  (hchi : Irr.ofOrdinary chi = J.character s u)
  (hCoefficient : Irr.galoisConjugate hUpperBrauer sigma (J.character s u) =
    J.character tSigma uSigma)
  (hField : Irr.domainConjugate phiUpper (J.character s u) = J.character tField uField)
  (hbeta : Irr.ofOrdinary beta = (sameLabel D u).val.twist (S.epsilon s))
  (hSigmaLabel : (sameLabel D uSigma).val =
    Irr.galoisConjugate hLowerBrauer sigma (sameLabel D u).val)
  (hFieldLabel : (sameLabel D uField).val =
    Irr.domainConjugate (InductionTransport.subgroupEquiv phiLower C C hstable)
      (sameLabel D u).val)
  (hAct : ∀ b v, (actMinus b v).val =
    Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b) v.val)
  (hCoeffLine : LinearCharacterGalois.coefficient sigma (S.epsilon s) = S.epsilon tSigma)
  (hFieldLine : (S.epsilon s).comp
    (InductionTransport.subgroupEquiv phiLower C C hstable).toMonoidHom = S.epsilon tField)
  (hConjLine : ∀ b t, (S.epsilon t).comp
    (NormalInductionCriterion.normalConjugation C b).toMonoidHom = S.epsilon (moveMinus b t))

include hqPlus hqMinus hmove reindex hPlus hMinus hInd hchi hCoefficient hField
  hbeta hSigmaLabel hFieldLabel hAct hCoeffLine hFieldLine hConjLine in
theorem original_combined_return :
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter (phiUpper g)) ↔
      ∀ g, sigma (lambda.closureCharacter g) = lambda.closureCharacter (phiLower g) := by
  rw [original_upper_pair_return D movePlus actPlus J chi hUpperBrauer sigma phiUpper
    s tSigma tField u uSigma uField hchi hCoefficient hField]
  rw [E8RealOddOriginalTwistReturnsR50.original_lower_pair_return C D S beta lambda
    hInd hLowerBrauer phiLower hstable sigma s tSigma tField u uSigma uField
    moveMinus actMinus hbeta hSigmaLabel hFieldLabel hAct hCoeffLine hFieldLine hConjLine]
  exact original_pair_orbits D S qPlus qMinus hqPlus hqMinus movePlus moveMinus
    actPlus actMinus hmove reindex hPlus hMinus tSigma tField uSigma uField

end Comparison

set_option pp.maxSteps 20000 in
#check JordanSource
set_option pp.maxSteps 20000 in
#check JordanSource.mk
set_option pp.maxSteps 20000 in
#check original_upper_pair_return
set_option pp.maxSteps 20000 in
#check original_combined_return

end Feit.E8RealOddOriginalReturnComparisonR50
