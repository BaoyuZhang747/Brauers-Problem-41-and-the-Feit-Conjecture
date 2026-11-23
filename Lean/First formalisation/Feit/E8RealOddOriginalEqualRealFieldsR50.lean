import Feit.E8RealOddOriginalReturnComparisonR50
import Feit.CanonicalExtensionNumberField

/-! Equal real fields of the SAME original upper and induced lower.
The common fixedness criterion is the identity-field-power specialization
of the native return comparison. Reality uses the SAME canonical Jordan
pair and a rational inverter, not algebraic inversion alone. -/

noncomputable section
namespace Feit.E8RealOddOriginalEqualRealFieldsR50

private theorem field_le_of_fixed_implication
    {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (chi : OrdinaryIrreducibleCharacter G) (lambda : OrdinaryIrreducibleCharacter H)
    (hfix : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter g) →
        ∀ h, sigma (lambda.closureCharacter h) = lambda.closureCharacter h) :
    lambda.field ≤ chi.field := by
  apply CanonicalExtensionField.characterField_le_of_conductors_fixed
    lambda.character chi.field chi.hasCyclotomicConductor lambda.hasCyclotomicConductor
  intro sigma h
  have hchi : FixesFieldInCyclotomicClosure chi.field sigma.val :=
    (fixesFieldInCyclotomicClosure_iff chi.hasCyclotomicConductor.le_closure sigma.val).mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property)
  exact hfix sigma.val ((chi.fixes_field_iff_fixes_closureCharacter sigma.val).mp hchi) h

theorem original_equal_fields
    {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (chi : OrdinaryIrreducibleCharacter G) (lambda : OrdinaryIrreducibleCharacter H)
    (hfix : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter g) ↔
        ∀ h, sigma (lambda.closureCharacter h) = lambda.closureCharacter h) :
    lambda.field = chi.field := by
  exact le_antisymm
    (field_le_of_fixed_implication chi lambda (fun sigma => (hfix sigma).mp))
    (field_le_of_fixed_implication lambda chi (fun sigma => (hfix sigma).mpr))

section RationalInverter
open E8RealOddOriginalUnipotentTransportR50 E8RealOddOriginalReturnComparisonR50
variable {G Cplus Cminus B T P : Type*}
  [Group G] [Finite G] [Group Cplus] [Group Cminus] [Group B]
  (D : Source Cplus Cminus B)
  (move : P → T → T) (act : P → D.plus → D.plus)
  (J : JordanSource (G := G) D move act)
  (chi : OrdinaryIrreducibleCharacter G) (hBrauer : BrauerRealisationInput G)
  (s sInv : T) (u : D.plus)
  (hchi : Irr.ofOrdinary chi = J.character s u)
  (hConjugation : Irr.galoisConjugate hBrauer closureConjugation (J.character s u) =
    J.character sInv u)

include hchi hConjugation in
/-- The rational inverter is the preceding fixed-normalizer Lang output;
its action on the SAME real unipotent label is the original opposition
calculation. Neither reality of chi nor field containment is input. -/
theorem original_upper_real (a : P) (hinverts : sInv = move a s)
    (hlabel : act a u = u) :
    ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g := by
  have hpair : J.character sInv u = J.character s u :=
    (J.orbit sInv s u u).mpr ⟨a, hinverts, hlabel.symm⟩
  have hc : Irr.galoisConjugate hBrauer closureConjugation (Irr.ofOrdinary chi) =
      Irr.ofOrdinary chi := by rw [hchi, hConjugation, hpair]
  intro g
  have hv := congrArg (fun psi : Irr G => psi.closureValue g) hc
  rw [Irr.closureValue_galoisConjugate] at hv
  have hclosure : (Irr.ofOrdinary chi).closureValue g = chi.closureCharacter g := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, Irr.coe_ofOrdinary, OrdinaryIrreducibleCharacter.closureCharacter_coe]
  simpa only [hclosure] using hv

end RationalInverter

theorem original_same_real_fields
    {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (chi : OrdinaryIrreducibleCharacter G) (lambda : OrdinaryIrreducibleCharacter H)
    (hfix : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter g) ↔
        ∀ h, sigma (lambda.closureCharacter h) = lambda.closureCharacter h)
    (hreal : ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g) :
    lambda.field = chi.field ∧
      (∀ h, closureConjugation (lambda.closureCharacter h) = lambda.closureCharacter h) ∧
      (∀ g, star (chi.character g) = chi.character g) ∧
      ∀ h, star (lambda.character h) = lambda.character h := by
  have hlower := (hfix closureConjugation).mp hreal
  refine ⟨original_equal_fields chi lambda hfix, hlower, ?_, ?_⟩
  · intro g
    simpa only [closureConjugation_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe]
      using congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hreal g)
  · intro h
    simpa only [closureConjugation_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe]
      using congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hlower h)

set_option pp.maxSteps 20000 in
#check original_equal_fields
set_option pp.maxSteps 20000 in
#check original_upper_real
set_option pp.maxSteps 20000 in
#check original_same_real_fields

end Feit.E8RealOddOriginalEqualRealFieldsR50
