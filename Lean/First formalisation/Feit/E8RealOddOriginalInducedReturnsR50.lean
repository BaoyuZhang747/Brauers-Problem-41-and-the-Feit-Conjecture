import Feit.NormalBaseCompositum
import Feit.InductionTransport

/-! The SAME induced lambda under a coefficient automorphism and a
subgroup-preserving field automorphism. All induction covariance and
normal-conjugacy criteria are retained native theorems. This is the lower
side of the original real-odd orbit comparison; the canonical Jordan pair
and same-label correspondence are not assumed to be already compared. -/

noncomputable section
namespace Feit.E8RealOddOriginalInducedReturnsR50
open NormalInductionCriterion

variable {M : Type*} [Group M] [Finite M]
  (C : Subgroup M) [C.Normal]
  (beta : OrdinaryIrreducibleCharacter C)
  (lambda : OrdinaryIrreducibleCharacter M)
  (hInd : lambda.character = inducedCharacterFunction C beta.character)
  (hBrauer : BrauerRealisationInput C)
  (phi : MulAut M) (hstable : ∀ x : M, phi x ∈ C ↔ x ∈ C)

include hInd hBrauer in
/-- The field operator may be any actual integral power, including negative
powers. No artificial order for the original nonsplit generator is used. -/
theorem original_induced_combined_return
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (∀ g, sigma (lambda.closureCharacter g) = lambda.closureCharacter (phi g)) ↔
      ∃ b : M, ∀ c : C, sigma (beta.closureCharacter c) =
        beta.closureCharacter
          (InductionTransport.subgroupEquiv phi C C hstable
            (normalConjugation C b c)) := by
  let R := hBrauer.realise beta
  let betaSigma := R.coefficientConjugate sigma
  let betaPhi := beta.pullbackOfEquiv
    (InductionTransport.subgroupEquiv phi C C hstable)
  have hvalues (c : C) : R.representation.character c = beta.closureCharacter c := by
    apply Subtype.ext
    exact R.affords c
  have hcoeff (c : C) : betaSigma.character c =
      (sigma (beta.closureCharacter c) : ℂ) := by
    change (R.coefficientConjugate sigma).character c = _
    rw [R.coefficientConjugate_character, hvalues]
  have hsigma (g : M) : (sigma (lambda.closureCharacter g) : ℂ) =
      inducedCharacterFunction C betaSigma.character g := by
    rw [NormalBaseCompositum.closure_induction_affords C beta lambda hInd]
    have hmap := map_inducedCharacterFunctionOver sigma.toRingHom C beta.closureCharacter g
    change sigma (inducedCharacterFunctionOver C beta.closureCharacter g) =
      inducedCharacterFunctionOver C (fun c => sigma (beta.closureCharacter c)) g at hmap
    rw [hmap]
    rw [cyclotomic_inducedCharacterFunction_coe]
    congr 1
    funext c
    exact (hcoeff c).symm
  have hphi (g : M) : inducedCharacterFunction C betaPhi.character g =
      lambda.character (phi g) := by
    calc
      _ = inducedCharacterFunction C beta.character (phi g) :=
        InductionTransport.induced phi C C hstable beta.character g
      _ = _ := (congrFun hInd (phi g)).symm
  have hcompare :
      (∀ g, sigma (lambda.closureCharacter g) = lambda.closureCharacter (phi g)) ↔
        inducedCharacterFunction C betaPhi.character =
          inducedCharacterFunction C betaSigma.character := by
    constructor
    · intro h
      funext g
      rw [hphi, ← hsigma]
      exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h g)).symm
    · intro h g
      apply Subtype.ext
      change (sigma (lambda.closureCharacter g) : ℂ) = lambda.character (phi g)
      rw [hsigma, ← hphi]
      exact (congrFun h g).symm
  rw [hcompare, induced_eq_iff_conjugate C betaPhi betaSigma]
  apply exists_congr
  intro b
  constructor
  · intro h c
    apply Subtype.ext
    change (sigma (beta.closureCharacter c) : ℂ) =
      beta.character (InductionTransport.subgroupEquiv phi C C hstable
        (normalConjugation C b c))
    rw [← hcoeff]
    exact (congrFun h c).symm
  · intro h
    funext c
    change beta.character (InductionTransport.subgroupEquiv phi C C hstable
      (normalConjugation C b c)) = betaSigma.character c
    rw [hcoeff]
    exact (congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h c)).symm

set_option pp.maxSteps 20000 in
#check original_induced_combined_return

end Feit.E8RealOddOriginalInducedReturnsR50
