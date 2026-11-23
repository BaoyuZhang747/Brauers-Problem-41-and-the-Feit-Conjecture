import Feit.E8RealOddOriginalReturnComparisonR50
import Feit.E8RealOddOriginalEqualRealFieldsR50

/-! The SAME real-odd pair for all coefficient automorphisms and integer
powers of the actual finite field actor. The coefficient/field equations
are the universal canonical-Jordan and central-duality equations, with
their parameters and unipotent labels transformed. Equality of returns,
fields and lower stabilizers are deductions, not inputs.

Negative powers below are powers in the finite automorphism groups. They
do not denote inverse morphisms of the algebraic Frobenius. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalReturnFamilyR51
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalPairOrbitsR50
open E8RealOddOriginalReturnComparisonR50

section Family
variable {G M Cplus B T P Q : Type*}
  [Group G] [Finite G] [Group M] [Finite M] [Group Cplus] [Group B]
  (C : Subgroup M) [C.Normal]
  (D : Source Cplus C B) (S : CentralSeries D T)
  (qPlus : P → Q) (qMinus : M → Q)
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
  (phiUpper : MulAut G) (phiLower : MulAut M)
  (hstable : ∀ j : ℤ, ∀ x : M, (phiLower ^ j) x ∈ C ↔ x ∈ C)
  (s : T) (u : D.plus)
  (tSigma : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → T)
  (uSigma : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) → D.plus)
  (tField : ℤ → T) (uField : ℤ → D.plus)
  (hchi : Irr.ofOrdinary chi = J.character s u)
  (hCoefficient : ∀ sigma, Irr.galoisConjugate hUpperBrauer sigma (J.character s u) =
    J.character (tSigma sigma) (uSigma sigma))
  (hField : ∀ j, Irr.domainConjugate (phiUpper ^ j) (J.character s u) =
    J.character (tField j) (uField j))
  (hbeta : Irr.ofOrdinary beta = (sameLabel D u).val.twist (S.epsilon s))
  (hSigmaLabel : ∀ sigma, (sameLabel D (uSigma sigma)).val =
    Irr.galoisConjugate hLowerBrauer sigma (sameLabel D u).val)
  (hFieldLabel : ∀ j, (sameLabel D (uField j)).val =
    Irr.domainConjugate (InductionTransport.subgroupEquiv (phiLower ^ j) C C (hstable j))
      (sameLabel D u).val)
  (hAct : ∀ b v, (actMinus b v).val =
    Irr.domainConjugate (NormalInductionCriterion.normalConjugation C b) v.val)
  (hCoeffLine : ∀ sigma, LinearCharacterGalois.coefficient sigma (S.epsilon s) =
    S.epsilon (tSigma sigma))
  (hFieldLine : ∀ j, (S.epsilon s).comp
    (InductionTransport.subgroupEquiv (phiLower ^ j) C C (hstable j)).toMonoidHom =
      S.epsilon (tField j))
  (hConjLine : ∀ b t, (S.epsilon t).comp
    (NormalInductionCriterion.normalConjugation C b).toMonoidHom = S.epsilon (moveMinus b t))

include hqPlus hqMinus hmove reindex hPlus hMinus hInd hchi hCoefficient hField
  hbeta hSigmaLabel hFieldLabel hAct hCoeffLine hFieldLine hConjLine in
/-- One fixed chi,beta,lambda and canonical family supply every return
comparison; no choice of character or representation depends on sigma,j. -/
theorem original_all_returns :
    ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (j : ℤ),
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter ((phiUpper ^ j) g)) ↔
        ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter ((phiLower ^ j) x) := by
  intro sigma j
  exact original_combined_return C D S qPlus qMinus hqPlus hqMinus
    movePlus moveMinus actPlus actMinus hmove reindex hPlus hMinus J chi beta lambda
    hInd hUpperBrauer hLowerBrauer sigma (phiUpper ^ j) (phiLower ^ j) (hstable j)
    s (tSigma sigma) (tField j) u (uSigma sigma) (uField j)
    hchi (hCoefficient sigma) (hField j) hbeta (hSigmaLabel sigma) (hFieldLabel j)
    hAct (hCoeffLine sigma) (hFieldLine j) hConjLine

end Family

section Consequences
variable {G M : Type*} [Group G] [Finite G] [Group M] [Finite M]
  (chi : OrdinaryIrreducibleCharacter G) (lambda : OrdinaryIrreducibleCharacter M)
  (phiUpper : MulAut G) (phiLower : MulAut M)
  (hreturns : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (j : ℤ),
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter ((phiUpper ^ j) g)) ↔
      ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter ((phiLower ^ j) x))

include hreturns in
theorem original_coefficient_fixedness
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter g) ↔
      ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter x := by
  simpa only [zpow_zero, MulAut.one_apply] using hreturns sigma 0

include hreturns in
theorem original_field_power_fixedness (j : ℤ) :
    (∀ g, chi.character ((phiUpper ^ j) g) = chi.character g) ↔
      ∀ x, lambda.character ((phiLower ^ j) x) = lambda.character x := by
  have hc := hreturns (AlgEquiv.refl : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) j
  constructor
  · intro h x
    have hu : ∀ g, (AlgEquiv.refl : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (chi.closureCharacter g) =
        chi.closureCharacter ((phiUpper ^ j) g) := by
      intro g
      apply Subtype.ext
      exact (h g).symm
    have hl := (hc.mp hu) x
    exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) hl).symm
  · intro h g
    have hl : ∀ x, (AlgEquiv.refl : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lambda.closureCharacter x) =
        lambda.closureCharacter ((phiLower ^ j) x) := by
      intro x
      apply Subtype.ext
      exact (h x).symm
    have hu := (hc.mpr hl) g
    exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu).symm

include hreturns in
theorem original_field_equality_and_reality
    (hreal : ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g) :
    lambda.field = chi.field ∧
      (∀ x, closureConjugation (lambda.closureCharacter x) = lambda.closureCharacter x) ∧
      (∀ g, star (chi.character g) = chi.character g) ∧
      ∀ x, star (lambda.character x) = lambda.character x := by
  exact E8RealOddOriginalEqualRealFieldsR50.original_same_real_fields chi lambda
    (original_coefficient_fixedness chi lambda phiUpper phiLower hreturns) hreal

end Consequences

set_option pp.maxSteps 20000 in
#check original_all_returns
set_option pp.maxSteps 20000 in
#check original_coefficient_fixedness
set_option pp.maxSteps 20000 in
#check original_field_power_fixedness
set_option pp.maxSteps 20000 in
#check original_field_equality_and_reality
end Feit.E8RealOddOriginalReturnFamilyR51
