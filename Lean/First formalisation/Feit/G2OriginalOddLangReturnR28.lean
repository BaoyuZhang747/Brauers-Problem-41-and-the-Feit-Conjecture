import Feit.G2OriginalOddLangR28
import Feit.CyclicNormCarrierGalois

/-! The coefficient return of the SAME odd Lang line. The quotient line's
generator value is an internal upper/lower composition hypothesis, never a
published matching input. A single complex extension agrees on all of Qab. -/

noncomputable section
namespace Feit.G2OriginalOddLangReturnR28
open CyclicNormCarrier G2OriginalOddLangR28

section LineIdentification
variable {A : Type*} [Group A] [Finite A] (N M : Subgroup A) [N.Normal] (h : A)
  (hMN : M ≤ N) (hc : h ∈ Subgroup.centralizer (M : Set A))
  (hp : h ^ period N h ∈ M) (beta : M →* ℂˣ)
  (Y : carrier M h →* ℂˣ)
  (hY : ∀ m : M, Y (Subgroup.inclusion (le_carrier M h) m) = beta m)

include hMN hc hp hY in
theorem prescribed_line_return
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A ⧸ N →* ℂˣ)
    (hfix : LinearCharacterGalois.coefficient tau beta = beta)
    (hgen : ell (QuotientGroup.mk' N h) = CyclotomicKummerCocycle.complexRatio
      (LinearCharacterGalois.closure Y (generator M h)) tau) :
    LinearCharacterGalois.coefficient tau Y =
      (ell.comp ((QuotientGroup.mk' N).comp (carrier M h).subtype)) * Y := by
  let t := LinearCharacterGalois.closure Y (generator M h)
  have ht : Units.map cyclotomicClosure.subtype.toMonoidHom t = Y (generator M h) := by
    apply Units.ext
    exact LinearCharacterGalois.closure_coe Y (generator M h)
  have hbeta : (Units.map cyclotomicClosure.subtype.toMonoidHom t) ^ period N h =
      beta ⟨h ^ period N h, hp⟩ := by
    rw [ht, ← map_pow]
    have he : generator M h ^ period N h =
        Subgroup.inclusion (le_carrier M h) ⟨h ^ period N h, hp⟩ := Subtype.ext rfl
    rw [he, hY]
  have he : line N M h hMN hc hp beta
      (Units.map cyclotomicClosure.subtype.toMonoidHom t) hbeta = Y := by
    apply line_hom_ext N M h hMN hc hp
    · intro m
      rw [line_subgroup, hY]
    · rw [line_generator, ht]
  have hr := coefficient_line_return N M h hMN hc hp beta t hbeta tau ell hfix hgen
  rw [he] at hr
  exact hr
end LineIdentification

section Original
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]

attribute [local instance] G2OriginalFixedSixR28.lower_commutative

theorem beta_coefficient_fixed
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) :
    LinearCharacterGalois.coefficient tau (beta sigma recognition f hf a ha) =
      beta sigma recognition f hf a ha := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hm : (((LinearCharacterGalois.closure (beta sigma recognition f hf a ha) m :
      cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField 3 := by
    rw [LinearCharacterGalois.closure_coe, ← beta_field sigma recognition f hf a ha]
    exact mem_characterField _ m
  rw [hfixK _ hm, LinearCharacterGalois.closure_coe]

theorem same_line_return
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f)
    (Y : carrier (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha) →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf a ha)
        (langElement sigma recognition f hf a ha)) (langEquiv sigma recognition f hf a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (hYI : (Y (generator (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha)) : ℂ) = Complex.I)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z)
    (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ))
    (ell : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf) ⧸
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) →* ℂˣ)
    (hell : (ell (CyclicAutomorphismAmbient.generator
      (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))) : ℂ) =
        delta Complex.I / Complex.I) :
    LinearCharacterGalois.coefficient tau Y =
      (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f)
        (Nat.mul_pos (by decide) hf))).comp
          (carrier (langLower sigma recognition f hf a ha)
            (langElement sigma recognition f hf a ha)).subtype)) * Y := by
  let M := langLower sigma recognition f hf a ha
  let h := langElement sigma recognition f hf a ha
  let N := LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)
  have hMN : M ≤ N := LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _
  have hc : h ∈ Subgroup.centralizer (M : Set (LangCarrierGeometryR11.Ambient
      sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
    LangCarrierGeometryR11.element_centralizes _ _ _ _ _ _ _ _
  have hp : h ^ period N h ∈ M := by
    rw [LangCarrierGeometryR11.element_period sigma (2 * f) (Nat.mul_pos (by decide) hf)
      (G2OriginalFixedSixR28.lower sigma recognition)
      (G2OriginalFixedSixR28.lower_fixed sigma recognition)
      (G2OriginalFixedSixR28.originalV sigma recognition) a ha horder]
    rw [LangCarrierGeometryR11.element_power]
    exact (langEquiv sigma recognition f hf a ha
      (G2OriginalFixedSixR28.originalV sigma recognition)).property
  apply prescribed_line_return N M h hMN hc hp (beta sigma recognition f hf a ha) Y
  · intro m
    obtain ⟨l, rfl⟩ := (langEquiv sigma recognition f hf a ha).surjective m
    rw [hY, beta_original]
  · exact beta_coefficient_fixed sigma recognition f hf a ha tau hfixK
  · have hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator
        (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) :=
      (CyclicAutomorphismAmbient.quotientEquiv
        (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
          (Nat.mul_pos (by decide) hf))).injective rfl
    apply Units.ext
    change (ell (QuotientGroup.mk' N h) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (LinearCharacterGalois.closure Y (generator M h)) tau :
        cyclotomicClosure) : ℂ)
    rw [hq, hell, CyclotomicKummerCocycle.ratio_val, IntermediateField.coe_div,
      ← hagree, LinearCharacterGalois.closure_coe, hYI]
end Original

end Feit.G2OriginalOddLangReturnR28
