import Feit.FiniteCyclotomicExponentTests
import Feit.FiniteCyclicAmbient

/-! Residue-unit tests imply the exact finite cyclic matching criterion.
The original coefficient representation is preserved. A multiple of the
actual group exponent derives all ambient bounds; smaller moduli remain
available with explicit containment and scalar-order proofs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicMatching
open FiniteCyclicCarrier FiniteCyclotomicExponentTests

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)
  (X : CharacterExtensions T (Irr.ofOrdinary ρ))
  {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ e : E, (R.character e : ℂ) = X e)
  (h : E) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
    c ^ j = FiniteCyclicCentralCharacter.line T hZT ρ ⟨h ^ j, hj⟩)
  (hρ : ρ.field ≤ baseField T hZT ρ h c) (hE : BrauerRealisationInput E)
  (m : ℕ) [NeZero m]
  (hK : baseField T hZT ρ h c ≤ cyclotomicField m)
  (hX : ∀ g : E, X g ∈ cyclotomicField m) (hc : c ^ m = 1)

include hc in
theorem generatorTest_of_exponent_tests
    (htest : ExponentTests m T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) hK hX h c) :
    GeneratorTest T hZT ρ X R hR h c hpower hρ hE :=
  generatorTest_of_finite_tests T hZT ρ X R hR h c hpower hρ hE
    (cyclotomicField m) hK (cyclotomicField_le_closure (NeZero.pos m)) hX
    (FiniteCyclotomicExponentTests.scalar_mem m c hc)
    (finiteTests_of_exponentTests m T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) hK hX h c hc htest)

include hρ hE hc in
theorem exists_matched_pair_of_exponent_tests
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier (Subgroup.centralizer (T : Set E))
      (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (htest : ExponentTests m T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) hK hX h c) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
        ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ orderOf (QuotientGroup.mk' T h)) :=
  exists_matched_pair T hZT ρ X R hR h c hpower hρ hE hgen hproper
    (generatorTest_of_exponent_tests T hZT ρ X R hR h c hpower hρ hE
      m hK hX hc htest)

/-- The exponent bound derives the scalar order, upper-value and lower-field
conditions. The only remaining finite tests are actual character identities. -/
theorem generatorTest_of_bounded_exponent_tests (hm : Monoid.exponent E ∣ m)
    (htest : ExponentTests m T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c)
      (FiniteCyclicAmbient.baseField_le T hZT ρ X h c hpower m hm)
      (FiniteCyclicAmbient.upper_values_mem T ρ X m hm) h c) :
    GeneratorTest T hZT ρ X R hR h c hpower hρ hE :=
  generatorTest_of_exponent_tests T hZT ρ X R hR h c hpower hρ hE m
    (FiniteCyclicAmbient.baseField_le T hZT ρ X h c hpower m hm)
    (FiniteCyclicAmbient.upper_values_mem T ρ X m hm)
    (FiniteCyclicAmbient.scalar_pow T hZT ρ h c hpower m hm) htest

include hρ hE in
theorem exists_matched_pair_of_bounded_exponent_tests (hm : Monoid.exponent E ∣ m)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier (Subgroup.centralizer (T : Set E))
      (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (htest : ExponentTests m T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c)
      (FiniteCyclicAmbient.baseField_le T hZT ρ X h c hpower m hm)
      (FiniteCyclicAmbient.upper_values_mem T ρ X m hm) h c) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
        ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ orderOf (QuotientGroup.mk' T h)) :=
  exists_matched_pair T hZT ρ X R hR h c hpower hρ hE hgen hproper
    (generatorTest_of_bounded_exponent_tests T hZT ρ X R hR h c hpower hρ hE
      m hm htest)

end Feit.FiniteCyclicMatching
