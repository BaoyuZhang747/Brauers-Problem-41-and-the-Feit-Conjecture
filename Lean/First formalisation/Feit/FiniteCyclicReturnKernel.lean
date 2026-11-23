import Feit.FiniteCyclicCarrierReturn
import Feit.CyclicNormCommonReturn

/-! Exact kernels used by fin:cyclic-pair. All fixed fields and return lines
refer to the actual characters and the same coefficient automorphism. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicReturnKernel

theorem fixes_sup_iff (K L : IntermediateField ℚ ℂ)
    (hK : K ≤ cyclotomicClosure) (hL : L ≤ cyclotomicClosure)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    FixesFieldInCyclotomicClosure (K ⊔ L) σ ↔
      FixesFieldInCyclotomicClosure K σ ∧ FixesFieldInCyclotomicClosure L σ := by
  have he : IntermediateField.restrict (sup_le hK hL) =
      IntermediateField.restrict hK ⊔ IntermediateField.restrict hL := by
    apply IntermediateField.lift_injective cyclotomicClosure
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_restrict]
  rw [fixesFieldInCyclotomicClosure_iff (sup_le hK hL), he,
    ← IntermediateField.mem_fixingSubgroup_iff, IntermediateField.fixingSubgroup_sup]
  simp only [Subgroup.mem_inf, IntermediateField.mem_fixingSubgroup_iff,
    fixesFieldInCyclotomicClosure_iff hK, fixesFieldInCyclotomicClosure_iff hL]

variable {G : Type*} [Group G] [Finite G]

theorem coefficient_eq_self_iff (Y : G →* ℂˣ)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    LinearCharacterGalois.coefficient σ Y = Y ↔
      FixesFieldInCyclotomicClosure (characterField (fun g => (Y g : ℂ))) σ := by
  let χ := OrdinaryIrreducibleCharacter.ofLinearCharacter Y
  have hc : χ.character = fun g => (Y g : ℂ) := by
    funext g
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y g
  change _ ↔ FixesFieldInCyclotomicClosure (characterField _) σ
  rw [← hc, ← show χ.field = characterField χ.character from rfl,
    χ.fixes_field_iff_fixes_closureCharacter]
  have hv (g : G) : χ.closureCharacter g = (LinearCharacterGalois.closure Y g : cyclotomicClosure) := by
    apply Subtype.ext
    rw [OrdinaryIrreducibleCharacter.closureCharacter_coe, hc, LinearCharacterGalois.closure_coe]
  constructor
  · intro he g
    rw [hv]
    apply Subtype.ext
    rw [← LinearCharacterGalois.coefficient_coe, he, LinearCharacterGalois.closure_coe]
  · intro he
    apply MonoidHom.ext
    intro g
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe, ← hv, he g, hv,
      LinearCharacterGalois.closure_coe]

omit [Finite G] in
theorem line_eq_one_iff_generator (g : G) (hgen : Subgroup.zpowers g = ⊤)
    (ℓ : G →* ℂˣ) : ℓ = 1 ↔ ℓ g = 1 := by
  constructor
  · intro he; rw [he]; rfl
  · intro he
    apply MonoidHom.ext
    intro x
    have hx : x ∈ Subgroup.zpowers g := by rw [hgen]; trivial
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp [he]

variable (T : Subgroup G) [T.Normal] (ρ : Irr T) (X : CharacterExtensions T ρ)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hρ : ρ.field ≤ K)
  (hG : BrauerRealisationInput G)

theorem returnLine_eq_one_iff (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    CyclicNormExtensionReturns.returnLine T ρ X K hK hρ hG σ = 1 ↔
      FixesFieldInCyclotomicClosure X.val.field σ.val := by
  constructor
  · intro he
    have hs := CyclicNormExtensionReturns.returnLine_smul T ρ X K hK hρ hG σ
    have h1 : (1 : G ⧸ T →* ℂˣ) • X = X := by
      apply CharacterExtensions.ext
      intro x
      rw [CharacterExtensions.smul_apply]
      simp
    rw [he, h1] at hs
    apply (Irr.galoisConjugate_eq_self_iff hG σ.val X.val).mp
    exact (congrArg Subtype.val hs).symm
  · exact CyclicNormExtensionReturns.returnLine_eq_one_of_fixed T ρ X K hK hρ hG σ

end Feit.FiniteCyclicReturnKernel

namespace Feit.FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E]
  (Z : Subgroup E) [Z.Normal] (h : E) (ν : Z →* ℂˣ) (c : ℂˣ)
  (hinv : ∀ z : Z, ν (conjugationAction Z h z) = ν z)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Z, c ^ j = ν ⟨h ^ j, hj⟩)

theorem rootRatio_eq_one_iff (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hν : LinearCharacterGalois.coefficient σ ν = ν) :
    rootRatio Z h ν c hinv hpower σ = 1 ↔
      FixesFieldInCyclotomicClosure (valueField Z ν c) σ := by
  rw [← line_field Z h ν c hinv hpower,
    ← FiniteCyclicReturnKernel.coefficient_eq_self_iff]
  constructor
  · intro he
    have ht : (1 : E ⧸ Z →* ℂˣ) (QuotientGroup.mk' Z h) =
        rootRatio Z h ν c hinv hpower σ := he.symm
    have hs := coefficient_line_return Z h Z le_rfl ν c hinv hpower σ 1 hν ht
    apply MonoidHom.ext
    intro x
    have hx := DFunLike.congr_fun hs x
    simpa only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
      one_mul] using hx
  · intro he
    have ht := DFunLike.congr_fun he (generator Z h)
    rw [line_generator] at ht
    change _ / c = 1
    exact div_eq_one.mpr ht

end Feit.FiniteCyclicCarrier
