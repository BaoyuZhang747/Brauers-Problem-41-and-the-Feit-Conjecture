import Feit.FiniteCyclicMatching
import Feit.CyclicNormGaloisRestriction

/-! The exact finite verification principle in finite_cyclic.tex 95--101.
The inputs are complete character identities and the generator identity
for actual automorphisms of one finite normal field. Restriction and the
uniqueness of quotient twisting derive the closure-wide return criterion.
No character-table or family-specific identity is asserted here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicVerification

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (θ : Irr T) (X : CharacterExtensions T θ)
  (K Ω : IntermediateField ℚ ℂ) [Normal ℚ Ω]
  (hK : K ≤ Ω) (hΩ : Ω ≤ cyclotomicClosure)
  (hX : ∀ g : E, X g ∈ Ω) (h : E) (c : ℂˣ) (hc : (c : ℂ) ∈ Ω)

/-- The literal finite-field tests: compare the entire character, and
then compare the return line at the prescribed quotient generator. -/
def FiniteTests : Prop :=
  ∀ τ : (IntermediateField.restrict hK).fixingSubgroup,
    ∃ ℓ : E ⧸ T →* ℂˣ,
      (∀ g : E, (τ.val ⟨X g, hX g⟩ : ℂ) =
        (ℓ (QuotientGroup.mk' T g) : ℂ) * X g) ∧
      (ℓ (QuotientGroup.mk' T h) : ℂ) = (τ.val ⟨(c : ℂ), hc⟩ : ℂ) / (c : ℂ)

omit [Normal ℚ Ω] in
/-- When the chosen field is finite over Q, the automorphisms tested
above form an actual finite type. -/
theorem finite_test_domain [FiniteDimensional ℚ Ω] :
    Finite (IntermediateField.restrict hK).fixingSubgroup := inferInstance

theorem restricted_character_value
    (σ : (IntermediateField.restrict (hK.trans hΩ)).fixingSubgroup) (g : E) :
    ((CyclicNormGaloisRestriction.restriction K Ω hK hΩ σ).val ⟨X g, hX g⟩ : ℂ) =
      (σ.val (X.val.closureValue g) : ℂ) := by
  have he := CyclicNormGaloisRestriction.restriction_commutes K Ω hK hΩ σ ⟨X g, hX g⟩
  have hv : IntermediateField.inclusion hΩ (⟨X g, hX g⟩ : Ω) =
      X.val.closureValue g := Subtype.ext (Irr.closureValue_coe X.val g).symm
  rw [hv] at he
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) he

/-- Full-character comparison identifies the unique actual return;
no division by potentially zero character values is used. -/
theorem returnLine_eq_of_complete_test (hθ : θ.field ≤ K) (hE : BrauerRealisationInput E)
    (σ : (IntermediateField.restrict (hK.trans hΩ)).fixingSubgroup)
    (ℓ : E ⧸ T →* ℂˣ)
    (htest : ∀ g : E,
      ((CyclicNormGaloisRestriction.restriction K Ω hK hΩ σ).val ⟨X g, hX g⟩ : ℂ) =
        (ℓ (QuotientGroup.mk' T g) : ℂ) * X g) :
    CyclicNormExtensionReturns.returnLine T θ X K (hK.trans hΩ) hθ hE σ = ℓ := by
  have he : CharacterExtensions.galois T θ hE σ.val
      (ExtensionGaloisCocycleAction.fixes_theta T θ K (hK.trans hΩ) hθ σ) X = ℓ • X := by
    apply CharacterExtensions.ext
    intro g
    rw [CharacterExtensions.galois_apply, CharacterExtensions.smul_apply]
    exact (restricted_character_value T θ X K Ω hK hΩ hX σ g).symm.trans (htest g)
  change CharacterExtensions.difference T θ _ X = ℓ
  rw [he, CharacterExtensions.smul_difference]

/-- Finite tests imply the literal closure return identity for any
chosen closure representative of the scalar c. -/
theorem generator_return (hθ : θ.field ≤ K) (hE : BrauerRealisationInput E)
    (ct : cyclotomicClosure) (hct : (ct : ℂ) = (c : ℂ))
    (htest : FiniteTests T θ X K Ω hK hX h c hc)
    (σ : (IntermediateField.restrict (hK.trans hΩ)).fixingSubgroup) :
    (CyclicNormExtensionReturns.returnLine T θ X K (hK.trans hΩ) hθ hE σ
      (QuotientGroup.mk' T h) : ℂ) = (σ.val ct : ℂ) / (c : ℂ) := by
  obtain ⟨ℓ, hchar, hgen⟩ := htest (CyclicNormGaloisRestriction.restriction K Ω hK hΩ σ)
  rw [returnLine_eq_of_complete_test T θ X K Ω hK hΩ hX hθ hE σ ℓ hchar]
  have he := CyclicNormGaloisRestriction.restriction_commutes K Ω hK hΩ σ
    (⟨(c : ℂ), hc⟩ : Ω)
  have hc' : IntermediateField.inclusion hΩ (⟨(c : ℂ), hc⟩ : Ω) = ct :=
    Subtype.ext hct.symm
  rw [hc'] at he
  exact hgen.trans (congrArg (fun z : cyclotomicClosure => (z : ℂ) / (c : ℂ)) he)

end Feit.FiniteCyclicVerification

namespace Feit.FiniteCyclicMatching
open FiniteCyclicCarrier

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
  (Ω : IntermediateField ℚ ℂ) [Normal ℚ Ω] [FiniteDimensional ℚ Ω]
  (hK : baseField T hZT ρ h c ≤ Ω) (hΩ : Ω ≤ cyclotomicClosure)
  (hX : ∀ g : E, X g ∈ Ω) (hc : (c : ℂ) ∈ Ω)

include hΩ in
/-- The finite-field tests derive the exact hypothesis of fin:cyclic-general. -/
theorem generatorTest_of_finite_tests
    (htest : FiniteCyclicVerification.FiniteTests T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) Ω hK hX h c hc) :
    GeneratorTest T hZT ρ X R hR h c hpower hρ hE := by
  intro σ
  apply Units.ext
  rw [generatorRatio_coe]
  exact FiniteCyclicVerification.generator_return T (Irr.ofOrdinary ρ) X
    (baseField T hZT ρ h c) Ω hK hΩ hX h c hc hρ hE
    (LinearCharacterGalois.closure (carrierLine T hZT ρ X R hR h c hpower)
      (generator (Subgroup.centralizer (T : Set E)) h))
    (by rw [LinearCharacterGalois.closure_coe]
        exact congrArg (fun z : ℂˣ => (z : ℂ)) (line_generator _ _ _ _ _ _))
    htest σ

include hρ hE hΩ in
/-- Finite complete-character and generator tests construct the same
matched pair, retaining the original upper coefficient representation. -/
theorem exists_matched_pair_of_finite_tests
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier (Subgroup.centralizer (T : Set E))
      (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (htest : FiniteCyclicVerification.FiniteTests T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) Ω hK hX h c hc) :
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
    (generatorTest_of_finite_tests T hZT ρ X R hR h c hpower hρ hE Ω hK hΩ hX hc htest)

end Feit.FiniteCyclicMatching
