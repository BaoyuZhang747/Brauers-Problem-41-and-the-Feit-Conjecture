import Feit.FiniteCyclicReturnKernel
import Feit.CharacterExtensionQuotientComparison
import Feit.TwoElementLinearCharacters

/-! The actual order-two quotient comparison in `red:q2-quadratic`.
The lower return is constructed from the prescribed linear character. The
field compositum equality proves equality of the two return kernels, and
the actual common quotient has only two linear characters. No equality of
returns or lower-character field conclusion is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticQuotientReturns

section LinearReturn
variable {H : Type*} [Group H] [Finite H] (M : Subgroup H) [M.Normal]
  (Y : H →* ℂˣ)

/-- The field of the literal restriction Y|M. -/
def lowerField : IntermediateField ℚ ℂ :=
  characterField (fun m : M => (Y (m : H) : ℂ))

def linearReturn (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (lowerField M Y) σ) : H ⧸ M →* ℂˣ :=
  QuotientGroup.lift M (LinearCharacterGalois.coefficient σ Y / Y) (by
    intro h hh
    change LinearCharacterGalois.coefficient σ Y h / Y h = 1
    apply div_eq_one.mpr
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have he := hσ (LinearCharacterGalois.closure Y h) (by
      rw [LinearCharacterGalois.closure_coe]
      exact mem_characterField (fun m : M => (Y (m : H) : ℂ)) ⟨h, hh⟩)
    rw [he, LinearCharacterGalois.closure_coe])

@[simp] theorem linearReturn_mk
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (lowerField M Y) σ) (h : H) :
    linearReturn M Y σ hσ (QuotientGroup.mk' M h) =
      LinearCharacterGalois.coefficient σ Y h / Y h := rfl

theorem linearReturn_eq_one_iff
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (lowerField M Y) σ) :
    linearReturn M Y σ hσ = 1 ↔
      FixesFieldInCyclotomicClosure (characterField (fun h => (Y h : ℂ))) σ := by
  rw [← FiniteCyclicReturnKernel.coefficient_eq_self_iff]
  constructor
  · intro he
    apply MonoidHom.ext
    intro h
    apply div_eq_one.mp
    exact congrArg (fun ℓ : H ⧸ M →* ℂˣ => ℓ (QuotientGroup.mk' M h)) he
  · intro he
    apply MonoidHom.ext
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective M q
    simp only [linearReturn_mk, he, div_self', MonoidHom.one_apply]

end LinearReturn

variable {A : Type*} [Group A] [Finite A]
  (T : Subgroup A) [T.Normal] (θ : Irr T) (X : CharacterExtensions T θ)
  (H : Subgroup A) (hcover : T ⊔ H = ⊤) (Y : H →* ℂˣ)

omit [T.Normal] in
private theorem lowerField_le_closure : lowerField (T.subgroupOf H) Y ≤ cyclotomicClosure := by
  let α := OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (T.subgroupOf H).subtype)
  have hα : α.field = lowerField (T.subgroupOf H) Y := by
    apply congrArg (characterField (G := T.subgroupOf H))
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [← hα]
  exact α.hasCyclotomicConductor.le_closure

variable (hθ : θ.field ≤ lowerField (T.subgroupOf H) Y)
  (hfields : lowerField (T.subgroupOf H) Y ⊔ X.val.field =
    characterField (fun h => (Y h : ℂ)))
  (hA : BrauerRealisationInput A)

include hcover hfields

/-- Exact source conclusion: the prescribed upper ordinary extension and
the original lower linear character have the same quotient return. -/
theorem same_quotient_return (hcard : Nat.card (A ⧸ T) = 2)
    (σ : (IntermediateField.restrict (lowerField_le_closure T H Y)).fixingSubgroup) :
    LinearCharacterGalois.coefficient σ.val Y =
      ((CyclicNormExtensionReturns.returnLine T θ X (lowerField (T.subgroupOf H) Y)
        (lowerField_le_closure T H Y) hθ hA σ).comp
          ((QuotientGroup.mk' T).comp H.subtype)) * Y := by
  have hσ : FixesFieldInCyclotomicClosure (lowerField (T.subgroupOf H) Y) σ.val :=
    (fixesFieldInCyclotomicClosure_iff (lowerField_le_closure T H Y) σ.val).mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ σ.val).mp σ.property)
  let a := CyclicNormExtensionReturns.returnLine T θ X (lowerField (T.subgroupOf H) Y)
    (lowerField_le_closure T H Y) hθ hA σ
  let b := linearReturn (T.subgroupOf H) Y σ.val hσ
  let e := CharacterExtensions.commonQuotientLineEquiv T H hcover
  have hc : Nat.card (H ⧸ T.subgroupOf H) = 2 :=
    (Nat.card_congr (CharacterExtensions.commonQuotientEquiv T H hcover).toEquiv).trans hcard
  have he : e a = 1 ↔ a = 1 := by
    constructor
    · intro ha
      exact e.injective (ha.trans (map_one e).symm)
    · intro ha
      rw [ha, map_one]
  have hk : e a = 1 ↔ b = 1 := by
    rw [he,
      FiniteCyclicReturnKernel.returnLine_eq_one_iff,
      linearReturn_eq_one_iff]
    have hXC : X.val.field ≤ cyclotomicClosure := by
      simpa only [Irr.realization_field] using X.val.realization.hasCyclotomicConductor.le_closure
    rw [← hfields, FiniteCyclicReturnKernel.fixes_sup_iff _ _
      (lowerField_le_closure T H Y) hXC]
    exact ⟨fun hx => ⟨hσ, hx⟩, And.right⟩
  have hab : e a = b := TwoElementLinearCharacters.eq_of_trivial_iff hc (e a) b hk
  apply MonoidHom.ext
  intro h
  apply (div_eq_iff_eq_mul).mp
  exact (congrArg (fun ℓ : H ⧸ T.subgroupOf H →* ℂˣ =>
    ℓ (QuotientGroup.mk' (T.subgroupOf H) h)) hab).symm

include hθ in
/-- Source-shaped simultaneous endpoint: one actual quotient line gives
both returns for the original X and Y, for every automorphism fixing k. -/
theorem exists_common_quotient_return (hcard : Nat.card (A ⧸ T) = 2)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (lowerField (T.subgroupOf H) Y) σ) :
    ∃ a : A ⧸ T →* ℂˣ,
      Irr.galoisConjugate hA σ X.val = X.val.twist (a.comp (QuotientGroup.mk' T)) ∧
      LinearCharacterGalois.coefficient σ Y =
        (a.comp ((QuotientGroup.mk' T).comp H.subtype)) * Y := by
  let s : (IntermediateField.restrict (lowerField_le_closure T H Y)).fixingSubgroup :=
    ⟨σ, (IntermediateField.mem_fixingSubgroup_iff _ σ).mpr
      ((fixesFieldInCyclotomicClosure_iff (lowerField_le_closure T H Y) σ).mp hσ)⟩
  refine ⟨CyclicNormExtensionReturns.returnLine T θ X (lowerField (T.subgroupOf H) Y)
    (lowerField_le_closure T H Y) hθ hA s, ?_,
    same_quotient_return T θ X H hcover Y hθ hfields hA hcard s⟩
  exact (congrArg Subtype.val (CyclicNormExtensionReturns.returnLine_smul T θ X
    (lowerField (T.subgroupOf H) Y) (lowerField_le_closure T H Y) hθ hA s)).symm

end Feit.QuadraticQuotientReturns
