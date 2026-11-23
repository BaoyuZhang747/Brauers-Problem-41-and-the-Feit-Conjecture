import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.CyclicNormCarrierGalois

/-! The mixed Whittaker carrier only normalizes its unipotent subgroup.
The existing normalizing line construction and the same Kummer ratio give
its coefficient return; centralization of the subgroup is unnecessary. -/

noncomputable section
set_option Elab.async false
open scoped Pointwise
namespace Feit.B3MixedOriginalCarrierReturnR50
open CyclicNormCarrier

variable {A : Type*} [Group A] [Finite A]

theorem normalizing_line_ext (M : Subgroup A) (h : A)
    (hn : h ∈ Subgroup.normalizer (M : Set A))
    (Y T : carrier M h →* ℂˣ)
    (hM : ∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) =
      T (Subgroup.inclusion (le_carrier M h) m))
    (hh : Y (generator M h) = T (generator M h)) : Y = T := by
  apply MonoidHom.ext
  intro x
  have hx := x.property
  change (x : A) ∈ (M ⊔ Subgroup.zpowers h : Subgroup A) at hx
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left M
    (Subgroup.zpowers h) (Subgroup.zpowers_le.mpr hn)] at hx
  obtain ⟨m, hm, t, ht, he⟩ := hx
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  have heH : Subgroup.inclusion (le_carrier M h) ⟨m, hm⟩ *
      generator M h ^ z = x := Subtype.ext he
  rw [← heH, map_mul, map_mul, map_zpow, map_zpow, hM, hh]

theorem original_carrier_return (N M : Subgroup A) [N.Normal] (h : A)
    (hMN : M ≤ N) (hn : h ∈ Subgroup.normalizer (M : Set A))
    (beta : M →* ℂˣ) (t : cyclotomicClosureˣ)
    (Y : carrier M h →* ℂˣ)
    (hYM : ∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) = beta m)
    (hYh : Y (generator M h) = Units.map cyclotomicClosure.subtype.toMonoidHom t)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : A ⧸ N →* ℂˣ)
    (hfix : LinearCharacterGalois.coefficient sigma beta = beta)
    (hgen : ell (QuotientGroup.mk' N h) =
      CyclotomicKummerCocycle.complexRatio t sigma) :
    LinearCharacterGalois.coefficient sigma Y =
      (ell.comp ((QuotientGroup.mk' N).comp (carrier M h).subtype)) * Y := by
  apply normalizing_line_ext M h hn
  · intro m
    have hcl : (LinearCharacterGalois.closure Y
        (Subgroup.inclusion (le_carrier M h) m) : cyclotomicClosure) =
        (LinearCharacterGalois.closure beta m : cyclotomicClosure) := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (hYM m)
    have hm : QuotientGroup.mk' N (m : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hMN m.property)
    apply Units.ext
    change (LinearCharacterGalois.coefficient sigma Y
      (Subgroup.inclusion (le_carrier M h) m) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (LinearCharacterGalois.coefficient sigma beta m : ℂ) =
      (ell (QuotientGroup.mk' N (m : A)) : ℂ) *
        (Y (Subgroup.inclusion (le_carrier M h) m) : ℂ)
    rw [hfix, hm, map_one, Units.val_one, one_mul]
    exact (congrArg (fun z : ℂˣ => (z : ℂ)) (hYM m)).symm
  · have hcl : (LinearCharacterGalois.closure Y (generator M h) :
        cyclotomicClosure) = t := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) hYh
    apply Units.ext
    change (LinearCharacterGalois.coefficient sigma Y (generator M h) : ℂ) = _
    rw [LinearCharacterGalois.coefficient_coe, hcl]
    change (sigma (t : cyclotomicClosure) : ℂ) =
      (ell (QuotientGroup.mk' N h) : ℂ) * (Y (generator M h) : ℂ)
    rw [hgen, hYh]
    change (sigma (t : cyclotomicClosure) : ℂ) =
      ((CyclotomicKummerCocycle.ratio t sigma : cyclotomicClosure) : ℂ) * (t : ℂ)
    rw [CyclotomicKummerCocycle.ratio_val, IntermediateField.coe_div]
    have ht : (t : ℂ) ≠ 0 := by
      intro hz
      apply t.ne_zero
      apply Subtype.ext
      exact hz
    exact (div_mul_cancel₀ _ ht).symm

theorem exists_original_carrier_returns (N M : Subgroup A) [N.Normal] (h : A)
    (hMN : M ≤ N) (hn : h ∈ Subgroup.normalizer (M : Set A))
    (hp : h ^ period N h ∈ M) (beta : M →* ℂˣ) (t : cyclotomicClosureˣ)
    (hinv : ∀ m : M, ∀ hm : h * (m : A) * h⁻¹ ∈ M,
      beta ⟨h * (m : A) * h⁻¹, hm⟩ = beta m)
    (hpower : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h =
      beta ⟨h ^ period N h, hp⟩)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (ell : Gamma → (A ⧸ N →* ℂˣ))
    (hfix : ∀ sigma : Gamma, LinearCharacterGalois.coefficient sigma.val beta = beta)
    (hgen : ∀ sigma : Gamma, ell sigma (QuotientGroup.mk' N h) =
      CyclotomicKummerCocycle.complexRatio t sigma.val) :
    carrier M h ⊓ N = M ∧ ∃ Y : carrier M h →* ℂˣ,
      (∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) = beta m) ∧
      Y (generator M h) = Units.map cyclotomicClosure.subtype.toMonoidHom t ∧
      ∀ sigma : Gamma, LinearCharacterGalois.coefficient sigma.val Y =
        ((ell sigma).comp ((QuotientGroup.mk' N).comp (carrier M h).subtype)) * Y := by
  obtain ⟨hi, Y, hYM, hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    N M h hMN hn hp beta (Units.map cyclotomicClosure.subtype.toMonoidHom t) hinv hpower
  exact ⟨hi, Y, hYM, hYh, fun sigma =>
    original_carrier_return N M h hMN hn beta t Y hYM hYh sigma.val
      (ell sigma) (hfix sigma) (hgen sigma)⟩

set_option pp.maxSteps 20000 in
#check normalizing_line_ext
set_option pp.maxSteps 20000 in
#check original_carrier_return
set_option pp.maxSteps 20000 in
#check exists_original_carrier_returns

end Feit.B3MixedOriginalCarrierReturnR50
