import Feit.CyclicNormCarrierLineTransport
import Feit.LinearCharacterGalois
import Feit.CyclotomicKummerCocycle

/-! Coefficient returns of the genuine carrier line use automorphisms of
the cyclotomic closure only. No extension to an automorphism of C is used. -/

noncomputable section
namespace Feit.CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A] (N M : Subgroup A) [N.Normal] (h : A)
    (hMN : M ≤ N) (hc : h ∈ Subgroup.centralizer (M : Set A))
    (hp : h ^ period N h ∈ M) (β : M →* ℂˣ) (t : cyclotomicClosureˣ)
    (hβ : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h =
      β ⟨h ^ period N h, hp⟩)

theorem coefficient_line_return
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : A ⧸ N →* ℂˣ)
    (hfix : LinearCharacterGalois.coefficient σ β = β)
    (hgen : ℓ (QuotientGroup.mk' N h) = CyclotomicKummerCocycle.complexRatio t σ) :
    LinearCharacterGalois.coefficient σ
      (line N M h hMN hc hp β (Units.map cyclotomicClosure.subtype.toMonoidHom t) hβ) =
      (ℓ.comp ((QuotientGroup.mk' N).comp (carrier M h).subtype)) *
        line N M h hMN hc hp β (Units.map cyclotomicClosure.subtype.toMonoidHom t) hβ := by
  let Y := line N M h hMN hc hp β (Units.map cyclotomicClosure.subtype.toMonoidHom t) hβ
  apply line_hom_ext N M h hMN hc hp
  · intro m
    have hcl : (LinearCharacterGalois.closure Y
        (Subgroup.inclusion (le_carrier M h) m) : cyclotomicClosure) =
        (LinearCharacterGalois.closure β m : cyclotomicClosure) := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (line_subgroup N M h hMN hc hp β _ hβ m)
    have hn : QuotientGroup.mk' N (m : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hMN m.property)
    apply Units.ext
    change (LinearCharacterGalois.coefficient σ Y
      (Subgroup.inclusion (le_carrier M h) m) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (LinearCharacterGalois.coefficient σ β m : ℂ) =
      ((ℓ (QuotientGroup.mk' N (m : A)) : ℂ) *
        (Y (Subgroup.inclusion (le_carrier M h) m) : ℂ))
    rw [hfix, hn, map_one, Units.val_one, one_mul]
    exact (congrArg (fun z : ℂˣ => (z : ℂ))
      (line_subgroup N M h hMN hc hp β _ hβ m)).symm
  · have hcl : (LinearCharacterGalois.closure Y (generator M h) : cyclotomicClosure) = t := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (line_generator N M h hMN hc hp β _ hβ)
    apply Units.ext
    change (LinearCharacterGalois.coefficient σ Y (generator M h) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (σ (t : cyclotomicClosure) : ℂ) =
      (ℓ (QuotientGroup.mk' N h) : ℂ) * (Y (generator M h) : ℂ)
    rw [hgen, line_generator]
    change (σ (t : cyclotomicClosure) : ℂ) =
      ((CyclotomicKummerCocycle.ratio t σ : cyclotomicClosure) : ℂ) * (t : ℂ)
    rw [CyclotomicKummerCocycle.ratio_val, IntermediateField.coe_div]
    have ht : (t : ℂ) ≠ 0 := by
      intro hz
      apply t.ne_zero
      apply Subtype.ext
      exact hz
    exact (div_mul_cancel₀ _ ht).symm

end Feit.CyclicNormCarrier
