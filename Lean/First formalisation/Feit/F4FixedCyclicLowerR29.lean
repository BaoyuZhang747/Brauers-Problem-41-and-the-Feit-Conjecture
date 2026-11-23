import Feit.LangCarrierSourceR11
import Feit.FaithfulCyclicCharacterExtensionR12

/-! The original pointwise-fixed C8 lower subgroup, with its pure outer
generator and one prescribed line fixed by every coefficient automorphism
fixing K8. Only the existing Lang carrier at n=a=1 is used. -/
noncomputable section
namespace Feit.F4FixedCyclicLowerR29
open scoped IsMulCommutative

variable {X : Type*} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
  (L0 : Subgroup X) [Finite L0] [IsCyclic L0]
  (hL0 : ∀ l : L0, sigma l.val = l.val) (hcard : Nat.card L0 = 8)

theorem trivialLang : (1 : X)⁻¹ * sigma^[r] (1 : X) = (1 : X)⁻¹ := by
  simp [iterate_map_one]

abbrev lower := LangCarrierGeometryR11.lower sigma r hr L0 hL0
  1 1 (trivialLang sigma r)

abbrev element := LangCarrierGeometryR11.element sigma r hr L0 hL0
  1 1 (trivialLang sigma r)

abbrev lowerEquiv : L0 ≃* lower sigma r hr L0 hL0 :=
  LangCarrierGeometryR11.lowerEquiv sigma r hr L0 hL0 1 1 (trivialLang sigma r)

theorem element_eq_outer : element sigma r hr L0 hL0 =
    SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut
      (EndomorphismFixedPeriodR11.automorphism sigma r hr)) := by
  apply SemidirectProduct.ext
  · apply Subtype.ext
    change (1 : X) * (sigma 1)⁻¹ = 1
    simp
  · rfl

theorem lowerEquiv_original (l : L0) :
    (lowerEquiv sigma r hr L0 hL0 l).val.left.val = l.val := by
  change (1 : X) * l.val * (1 : X)⁻¹ = l.val
  simp

include hcard in
theorem faithful_field (beta0 : L0 →* ℂˣ) (hb : Function.Injective beta0) :
    characterField (fun l => (beta0 l : ℂ)) = cyclotomicField 8 := by
  simpa only [hcard] using
    FaithfulCyclicCharacterExtensionR12.faithful_field beta0 hb

def beta (beta0 : L0 →* ℂˣ) : lower sigma r hr L0 hL0 →* ℂˣ :=
  beta0.comp (lowerEquiv sigma r hr L0 hL0).symm.toMonoidHom

include hcard in
theorem beta_field (beta0 : L0 →* ℂˣ) (hb : Function.Injective beta0) :
    characterField (fun l => (beta sigma r hr L0 hL0 beta0 l : ℂ)) =
      cyclotomicField 8 := by
  exact (characterField_comp_eq_of_surjective (fun l => (beta0 l : ℂ))
    (lowerEquiv sigma r hr L0 hL0).symm
    (lowerEquiv sigma r hr L0 hL0).symm.surjective).trans
      (faithful_field L0 hcard beta0 hb)

variable [Finite (EndomorphismFixedPeriodR11.fixed sigma r)]
  (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma r hr) = r)

include horder in
theorem same_carrier_line (beta0 : L0 →* ℂˣ) :
    (CyclicNormCarrier.carrier (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0) ⊓
      LangCarrierGeometryR11.normal sigma r hr = lower sigma r hr L0 hL0) ∧
    ∃! Y : CyclicNormCarrier.carrier (lower sigma r hr L0 hL0)
        (element sigma r hr L0 hL0) →* ℂˣ,
      (∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
        (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0))
          (lowerEquiv sigma r hr L0 hL0 l)) = beta0 l) ∧
      (Y (CyclicNormCarrier.generator (lower sigma r hr L0 hL0)
        (element sigma r hr L0 hL0)) : ℂ) = 1 := by
  apply LangCarrierSourceR11.source_carrier sigma r hr L0 hL0
    1 1 (trivialLang sigma r) horder beta0 1
  simp

include hcard horder in
theorem same_line_fixed (beta0 : L0 →* ℂˣ) (hb : Function.Injective beta0)
    (Y : CyclicNormCarrier.carrier (lower sigma r hr L0 hL0)
      (element sigma r hr L0 hL0) →* ℂˣ)
    (hY : ∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
      (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0))
        (lowerEquiv sigma r hr L0 hL0 l)) = beta0 l)
    (hY1 : (Y (CyclicNormCarrier.generator (lower sigma r hr L0 hL0)
      (element sigma r hr L0 hL0)) : ℂ) = 1)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 8 → tau z = z) :
    LinearCharacterGalois.coefficient tau Y = Y := by
  obtain ⟨Z, hZ, huniq⟩ := (same_carrier_line sigma r hr L0 hL0 horder beta0).2
  apply (huniq _ ?_).trans (huniq Y ⟨hY, hY1⟩).symm
  constructor
  · intro l
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hm : (((LinearCharacterGalois.closure Y (Subgroup.inclusion
        (CyclicNormCarrier.le_carrier (lower sigma r hr L0 hL0)
          (element sigma r hr L0 hL0)) (lowerEquiv sigma r hr L0 hL0 l)) :
        cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField 8 := by
      rw [LinearCharacterGalois.closure_coe, hY, ← faithful_field L0 hcard beta0 hb]
      exact mem_characterField _ l
    rw [hfixK _ hm, LinearCharacterGalois.closure_coe, hY]
  · have hv : (LinearCharacterGalois.closure Y (CyclicNormCarrier.generator
        (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0)) :
          cyclotomicClosure) = 1 := by
      apply Subtype.ext
      change (((LinearCharacterGalois.closure Y (CyclicNormCarrier.generator
        (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0)) :
          cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) = (1 : ℂ)
      rw [LinearCharacterGalois.closure_coe, hY1]
    rw [LinearCharacterGalois.coefficient_coe, hv, map_one]
    rfl

include hcard horder in
theorem exists_fixed_line : ∃ beta0 : L0 →* ℂˣ, Function.Injective beta0 ∧
    characterField (fun l => (beta0 l : ℂ)) = cyclotomicField 8 ∧
    ∃ Y : CyclicNormCarrier.carrier (lower sigma r hr L0 hL0)
        (element sigma r hr L0 hL0) →* ℂˣ,
      (∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
        (lower sigma r hr L0 hL0) (element sigma r hr L0 hL0))
          (lowerEquiv sigma r hr L0 hL0 l)) = beta0 l) ∧
      (Y (CyclicNormCarrier.generator (lower sigma r hr L0 hL0)
        (element sigma r hr L0 hL0)) : ℂ) = 1 ∧
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 8 → tau z = z) →
        LinearCharacterGalois.coefficient tau Y = Y := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L0)
  let beta0 := CyclicComplexPairingR3.primitiveCharacter g hg
  have hb := CyclicComplexPairingR3.primitiveCharacter_injective g hg
  obtain ⟨Y, hY, _⟩ := (same_carrier_line sigma r hr L0 hL0 horder beta0).2
  refine ⟨beta0, hb, faithful_field L0 hcard beta0 hb, Y, hY.1, hY.2, ?_⟩
  intro tau hfixK
  exact same_line_fixed sigma r hr L0 hL0 hcard horder beta0 hb Y hY.1 hY.2 tau hfixK

end Feit.F4FixedCyclicLowerR29
