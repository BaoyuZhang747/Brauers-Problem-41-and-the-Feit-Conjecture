import Feit.FiniteCyclicCarrierField
import Feit.LinearCharacterGalois
import Feit.CyclotomicMatchedPairs

/-! The literal generator test implies the complete coefficient return on
the nonsplit carrier. The line on Z is fixed because its values lie in K;
no common-return conclusion is included among the hypotheses. -/

noncomputable section
namespace Feit.FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E]
  (Z : Subgroup E) [Z.Normal] (h : E)

omit [Finite E] in
theorem hom_ext {L : Type*} [CommGroup L] (Y W : carrier Z h →* L)
    (hZ : Y.comp (Subgroup.inclusion (le_carrier Z h)) =
      W.comp (Subgroup.inclusion (le_carrier Z h)))
    (hh : Y (generator Z h) = W (generator Z h)) : Y = W := by
  apply MonoidHom.ext
  intro x
  obtain ⟨z, n, he⟩ := exists_zpow Z h x
  have heH : Subgroup.inclusion (le_carrier Z h) z * generator Z h ^ n = x :=
    Subtype.ext he
  rw [← heH, map_mul, map_mul, map_zpow, map_zpow, hh]
  exact congrArg (fun t : L => t * W (generator Z h) ^ n) (DFunLike.congr_fun hZ z)

variable (T : Subgroup E) [T.Normal] (hZT : Z ≤ T)
  (ν : Z →* ℂˣ) (c : ℂˣ)
  (hinv : ∀ z : Z, ν (conjugationAction Z h z) = ν z)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Z, c ^ j = ν ⟨h ^ j, hj⟩)

/-- The original generator value, regarded in the actual cyclotomic closure. -/
def closureRoot : cyclotomicClosureˣ :=
  LinearCharacterGalois.closure (line Z h ν c hinv hpower) (generator Z h)

@[simp] theorem closureRoot_coe :
    ((closureRoot Z h ν c hinv hpower : cyclotomicClosure) : ℂ) = (c : ℂ) := by
  rw [closureRoot, LinearCharacterGalois.closure_coe, line_generator]

def rootRatio (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℂˣ :=
  Units.map cyclotomicClosure.subtype.toMonoidHom
    (Units.map σ.toMonoidHom (closureRoot Z h ν c hinv hpower)) / c

include hZT in
theorem coefficient_line_return
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : E ⧸ T →* ℂˣ)
    (hν : LinearCharacterGalois.coefficient σ ν = ν)
    (htest : ℓ (QuotientGroup.mk' T h) = rootRatio Z h ν c hinv hpower σ) :
    LinearCharacterGalois.coefficient σ (line Z h ν c hinv hpower) =
      (ℓ.comp ((QuotientGroup.mk' T).comp (carrier Z h).subtype)) *
        line Z h ν c hinv hpower := by
  apply hom_ext Z h
  · apply MonoidHom.ext
    intro z
    have hz : QuotientGroup.mk' T (z : E) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hZT z.property)
    have hcl : (LinearCharacterGalois.closure (line Z h ν c hinv hpower)
        (Subgroup.inclusion (le_carrier Z h) z) : cyclotomicClosure) =
          (LinearCharacterGalois.closure ν z : cyclotomicClosure) := by
      apply Subtype.ext
      rw [LinearCharacterGalois.closure_coe, LinearCharacterGalois.closure_coe,
        line_subgroup]
    apply Units.ext
    change (LinearCharacterGalois.coefficient σ (line Z h ν c hinv hpower)
      (Subgroup.inclusion (le_carrier Z h) z) : ℂ) =
        ((ℓ (QuotientGroup.mk' T (z : E)) : ℂ) *
          (line Z h ν c hinv hpower (Subgroup.inclusion (le_carrier Z h) z) : ℂ))
    rw [LinearCharacterGalois.coefficient_coe, hcl,
      ← LinearCharacterGalois.coefficient_coe, hν, hz, map_one, Units.val_one,
      one_mul, line_subgroup]
  · change LinearCharacterGalois.coefficient σ (line Z h ν c hinv hpower)
      (generator Z h) = ℓ (QuotientGroup.mk' T h) *
        line Z h ν c hinv hpower (generator Z h)
    rw [htest, line_generator]
    change _ = (_ / c) * c
    rw [div_mul_cancel]
    rfl

omit [Z.Normal] in
theorem coefficient_fixed_of_field
    (K : IntermediateField ℚ ℂ)
    (hνK : characterField (fun z => (ν z : ℂ)) ≤ K)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure K σ) :
    LinearCharacterGalois.coefficient σ ν = ν := by
  apply MonoidHom.ext
  intro z
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hf := hσ (LinearCharacterGalois.closure ν z)
    (by rw [LinearCharacterGalois.closure_coe]; exact hνK (mem_characterField _ z))
  rw [hf, LinearCharacterGalois.closure_coe]

end Feit.FiniteCyclicCarrier
