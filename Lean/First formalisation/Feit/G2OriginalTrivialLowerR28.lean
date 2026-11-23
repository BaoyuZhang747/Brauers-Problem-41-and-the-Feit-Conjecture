import Feit.G2OriginalFixedThreeR28
import Feit.G2OriginalOddLangReturnR28
import Feit.G2OriginalLangPropernessR28

/-! The original order-three lower subgroup and pure exceptional outer
generator. The trivial Lang equation is proved internally. Its prescribed
line has trivial coefficient response; properness uses only the precise
published original untwisted G2 order input. -/
noncomputable section
namespace Feit.G2OriginalTrivialLowerR28

attribute [local instance] G2OriginalFixedThreeR28.lower_commutative

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f)

theorem trivialLang (r : ℕ) :
    (1 : X)⁻¹ * sigma^[r] (1 : X) = (1 : X)⁻¹ := by
  simp [iterate_map_one]

abbrev lower :=
  LangCarrierGeometryR11.lower sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedThreeR28.lower sigma recognition)
    (G2OriginalFixedThreeR28.lower_fixed sigma recognition)
    1 1 (trivialLang sigma (2 * f))

abbrev element :=
  LangCarrierGeometryR11.element sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedThreeR28.lower sigma recognition)
    (G2OriginalFixedThreeR28.lower_fixed sigma recognition)
    1 1 (trivialLang sigma (2 * f))

abbrev lowerEquiv : G2OriginalFixedThreeR28.lower sigma recognition ≃*
    lower sigma recognition f hf :=
  LangCarrierGeometryR11.lowerEquiv sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedThreeR28.lower sigma recognition)
    (G2OriginalFixedThreeR28.lower_fixed sigma recognition)
    1 1 (trivialLang sigma (2 * f))

theorem element_eq_outer : element sigma recognition f hf =
    SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut
      (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
        (Nat.mul_pos (by decide) hf))) := by
  apply SemidirectProduct.ext
  · apply Subtype.ext
    change (1 : X) * (sigma 1)⁻¹ = 1
    simp
  · rfl

theorem lowerEquiv_original (l : G2OriginalFixedThreeR28.lower sigma recognition) :
    (lowerEquiv sigma recognition f hf l).val.left.val = l.val := by
  change (1 : X) * l.val * (1 : X)⁻¹ = l.val
  simp

def beta : lower sigma recognition f hf →* ℂˣ :=
  (G2OriginalFixedThreeR28.originalPsi sigma recognition).comp
    (lowerEquiv sigma recognition f hf).symm.toMonoidHom

theorem lower_card : Nat.card (lower sigma recognition f hf) = 3 := by
  rw [← Nat.card_congr (lowerEquiv sigma recognition f hf).toEquiv]
  exact G2OriginalFixedThreeR28.lower_card sigma recognition

theorem beta_injective : Function.Injective (beta sigma recognition f hf) :=
  (G2OriginalFixedThreeR28.originalPsi_injective sigma recognition).comp
    (lowerEquiv sigma recognition f hf).symm.injective

theorem beta_field :
    characterField (fun l => (beta sigma recognition f hf l : ℂ)) = cyclotomicField 3 := by
  exact (characterField_comp_eq_of_surjective
    (fun l => (G2OriginalFixedThreeR28.originalPsi sigma recognition l : ℂ))
    (lowerEquiv sigma recognition f hf).symm
    (lowerEquiv sigma recognition f hf).symm.surjective).trans
      (G2OriginalFixedThreeR28.originalPsi_field sigma recognition)

theorem beta_original (l : G2OriginalFixedThreeR28.lower sigma recognition) :
    beta sigma recognition f hf (lowerEquiv sigma recognition f hf l) =
      G2OriginalFixedThreeR28.originalPsi sigma recognition l := by
  change G2OriginalFixedThreeR28.originalPsi sigma recognition
    ((lowerEquiv sigma recognition f hf).symm (lowerEquiv sigma recognition f hf l)) = _
  rw [MulEquiv.symm_apply_apply]

theorem same_carrier_line [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f) :
    (CyclicNormCarrier.carrier (lower sigma recognition f hf)
        (element sigma recognition f hf) ⊓
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) =
        lower sigma recognition f hf) ∧
    ∃! Y : CyclicNormCarrier.carrier (lower sigma recognition f hf)
        (element sigma recognition f hf) →* ℂˣ,
      (∀ l : G2OriginalFixedThreeR28.lower sigma recognition,
        Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
          (lower sigma recognition f hf) (element sigma recognition f hf))
          (lowerEquiv sigma recognition f hf l)) =
            G2OriginalFixedThreeR28.originalPsi sigma recognition l) ∧
      (Y (CyclicNormCarrier.generator (lower sigma recognition f hf)
        (element sigma recognition f hf)) : ℂ) = 1 := by
  apply LangCarrierSourceR11.source_carrier sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedThreeR28.lower sigma recognition)
    (G2OriginalFixedThreeR28.lower_fixed sigma recognition)
    1 1 (trivialLang sigma (2 * f)) horder
    (G2OriginalFixedThreeR28.originalPsi sigma recognition) 1
  simp

theorem beta_coefficient_fixed [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) :
    LinearCharacterGalois.coefficient tau (beta sigma recognition f hf) =
      beta sigma recognition f hf := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hm : (((LinearCharacterGalois.closure (beta sigma recognition f hf) m :
      cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField 3 := by
    rw [LinearCharacterGalois.closure_coe, ← beta_field sigma recognition f hf]
    exact mem_characterField _ m
  rw [hfixK _ hm, LinearCharacterGalois.closure_coe]

theorem same_line_fixed [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f)
    (Y : CyclicNormCarrier.carrier (lower sigma recognition f hf)
      (element sigma recognition f hf) →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedThreeR28.lower sigma recognition,
      Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier (lower sigma recognition f hf)
        (element sigma recognition f hf)) (lowerEquiv sigma recognition f hf l)) =
          G2OriginalFixedThreeR28.originalPsi sigma recognition l)
    (hY1 : (Y (CyclicNormCarrier.generator (lower sigma recognition f hf)
      (element sigma recognition f hf)) : ℂ) = 1)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) :
    LinearCharacterGalois.coefficient tau Y = Y := by
  let M := lower sigma recognition f hf
  let h := element sigma recognition f hf
  let N := LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)
  have hMN : M ≤ N := LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _
  have hc : h ∈ Subgroup.centralizer (M : Set (LangCarrierGeometryR11.Ambient
      sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
    LangCarrierGeometryR11.element_centralizes _ _ _ _ _ _ _ _
  have hp : h ^ CyclicNormCarrier.period N h ∈ M := by
    rw [LangCarrierGeometryR11.element_period sigma (2 * f) (Nat.mul_pos (by decide) hf)
      (G2OriginalFixedThreeR28.lower sigma recognition)
      (G2OriginalFixedThreeR28.lower_fixed sigma recognition)
      1 1 (trivialLang sigma (2 * f)) horder]
    rw [LangCarrierGeometryR11.element_power]
    exact (lowerEquiv sigma recognition f hf 1).property
  have hr := G2OriginalOddLangReturnR28.prescribed_line_return N M h hMN hc hp
    (beta sigma recognition f hf) Y (fun m => by
      obtain ⟨l, rfl⟩ := (lowerEquiv sigma recognition f hf).surjective m
      rw [hY, beta_original]) tau 1
    (beta_coefficient_fixed sigma recognition f hf tau hfixK)
  have ht : LinearCharacterGalois.closure Y (CyclicNormCarrier.generator M h) = 1 := by
    apply Units.ext
    apply Subtype.ext
    change (((LinearCharacterGalois.closure Y (CyclicNormCarrier.generator M h) :
      cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) = 1
    rw [LinearCharacterGalois.closure_coe, hY1]
  have hg : (1 : LangCarrierGeometryR11.Ambient sigma (2 * f)
      (Nat.mul_pos (by decide) hf) ⧸ N →* ℂˣ) (QuotientGroup.mk' N h) =
      CyclotomicKummerCocycle.complexRatio
        (LinearCharacterGalois.closure Y (CyclicNormCarrier.generator M h)) tau := by
    rw [ht]
    simp [CyclotomicKummerCocycle.complexRatio, CyclotomicKummerCocycle.ratio]
  apply MonoidHom.ext
  intro g
  have he := congrArg (fun Z : CyclicNormCarrier.carrier M h →* ℂˣ => Z g) (hr hg)
  simpa only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply, one_mul] using he

theorem lower_lt_normal
    (hcard : Nat.card (EndomorphismFixedPeriodR11.fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    lower sigma recognition f hf <
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _, ?_⟩
  intro he
  have hcM := lower_card sigma recognition f hf
  have hcN : Nat.card (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1) :=
    (Nat.card_congr (CyclicAutomorphismAmbient.normalEquiv
      (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))).toEquiv).symm.trans hcard
  rw [he, hcN] at hcM
  have hgt := G2OriginalLangPropernessR28.order_polynomial_large f hf
  omega

theorem carrier_lt_top [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f)
    (hcard : Nat.card (EndomorphismFixedPeriodR11.fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    CyclicNormCarrier.carrier (lower sigma recognition f hf)
      (element sigma recognition f hf) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hi := (same_carrier_line sigma recognition f hf horder).1
  rw [htop, top_inf_eq] at hi
  exact (ne_of_lt (lower_lt_normal sigma recognition f hf hcard)) hi.symm

end Feit.G2OriginalTrivialLowerR28
