import Feit.G2OriginalCoxeterLowerCarrierR29

/-! The same original Coxeter lower line has the entire prescribed alpha
return. The quotient line premise is an internal upper/lower composition
bridge. Exact lower geometry, ordinary trace and field are derived here. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalCoxeterLowerReturnR29
open EndomorphismFixedPeriodR11 CyclicNormCarrier G2OriginalCoxeterLowerCarrierR29

attribute [local instance] G2OriginalFixedSixR28.lower_commutative

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (n : G2OriginalFixedSixR28.lower sigma recognition) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹)
  [Fintype (fixed sigma (2 * f))]

theorem beta_coefficient_fixed
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) :
    LinearCharacterGalois.coefficient tau (beta sigma recognition f hf n a ha) =
      beta sigma recognition f hf n a ha := by
  apply MonoidHom.ext
  intro m
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hm : (((LinearCharacterGalois.closure (beta sigma recognition f hf n a ha) m :
      cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField 3 := by
    rw [LinearCharacterGalois.closure_coe, ← beta_field sigma recognition f hf n a ha]
    exact mem_characterField _ m
  rw [hfixK _ hm, LinearCharacterGalois.closure_coe]

theorem same_line_return
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (Y : carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha))
        (langEquiv sigma recognition f hf n a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (alpha : cyclotomicClosureˣ)
    (hYalpha : (Y (generator (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha)) : ℂ) = (alpha : cyclotomicClosure))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z)
    (ell : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf) ⧸
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) →* ℂˣ)
    (hell : (ell (CyclicAutomorphismAmbient.generator
      (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))) : ℂ) =
        ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    LinearCharacterGalois.coefficient tau Y =
      (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f)
        (Nat.mul_pos (by decide) hf))).comp
          (carrier (langLower sigma recognition f hf n a ha)
            (langElement sigma recognition f hf n a ha)).subtype)) * Y := by
  let M := langLower sigma recognition f hf n a ha
  let h := langElement sigma recognition f hf n a ha
  let N := LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)
  have hMN : M ≤ N := LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _
  have hc : h ∈ Subgroup.centralizer (M : Set (LangCarrierGeometryR11.Ambient
      sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
    LangCarrierGeometryR11.element_centralizes _ _ _ _ _ _ _ _
  have hp : h ^ period N h ∈ M := by
    rw [LangCarrierGeometryR11.element_period sigma (2 * f) (Nat.mul_pos (by decide) hf)
      (G2OriginalFixedSixR28.lower sigma recognition)
      (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha horder]
    rw [LangCarrierGeometryR11.element_power]
    exact (langEquiv sigma recognition f hf n a ha n).property
  have hroot : LinearCharacterGalois.closure Y (generator M h) = alpha := by
    apply Units.ext
    apply Subtype.ext
    exact (LinearCharacterGalois.closure_coe Y (generator M h)).trans hYalpha
  apply G2OriginalOddLangReturnR28.prescribed_line_return N M h hMN hc hp
    (beta sigma recognition f hf n a ha) Y
  · intro m
    obtain ⟨l, rfl⟩ := (langEquiv sigma recognition f hf n a ha).surjective m
    rw [hY, beta_original]
  · exact beta_coefficient_fixed sigma recognition f hf n a ha tau hfixK
  · have hq : QuotientGroup.mk' N h = CyclicAutomorphismAmbient.generator
        (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) :=
      (CyclicAutomorphismAmbient.quotientEquiv
        (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))).injective rfl
    apply Units.ext
    change (ell (QuotientGroup.mk' N h) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (LinearCharacterGalois.closure Y (generator M h)) tau :
        cyclotomicClosure) : ℂ)
    rw [hq, hroot, CyclotomicKummerCocycle.ratio_val]
    exact hell

theorem intersection
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) ⊓
      carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) =
        langLower sigma recognition f hf n a ha := by
  rw [inf_comm]
  exact LangCarrierGeometryR11.carrier_intersection sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha horder

def intersectionEquiv
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) ⊓
      carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) :
        Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf))) ≃*
      langLower sigma recognition f hf n a ha :=
  MulEquiv.subgroupCongr (intersection sigma recognition f hf n a ha horder)

def lowerAlpha
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    OrdinaryIrreducibleCharacter
      (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) ⊓
        carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) :
          Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter ((beta sigma recognition f hf n a ha).comp
    (intersectionEquiv sigma recognition f hf n a ha horder).toMonoidHom)

theorem lowerAlpha_field
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    (lowerAlpha sigma recognition f hf n a ha horder).field = cyclotomicField 3 := by
  change characterField (lowerAlpha sigma recognition f hf n a ha horder).character = _
  have he : (lowerAlpha sigma recognition f hf n a ha horder).character =
      (fun m => (beta sigma recognition f hf n a ha m : ℂ)) ∘
        intersectionEquiv sigma recognition f hf n a ha horder := by
    funext m
    exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ m
  rw [he, characterField_comp_eq_of_surjective _ _
    (intersectionEquiv sigma recognition f hf n a ha horder).surjective]
  exact beta_field sigma recognition f hf n a ha

theorem lower_trace
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (Y : carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha))
        (langEquiv sigma recognition f hf n a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (m : (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) ⊓
      carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) :
        Subgroup (LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf)))) :
    (Y ⟨(m : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf)), m.property.2⟩ : ℂ) =
      (lowerAlpha sigma recognition f hf n a ha horder).character m := by
  let l := (langEquiv sigma recognition f hf n a ha).symm
    (intersectionEquiv sigma recognition f hf n a ha horder m)
  have hl : langEquiv sigma recognition f hf n a ha l =
      intersectionEquiv sigma recognition f hf n a ha horder m :=
    (langEquiv sigma recognition f hf n a ha).apply_symm_apply _
  have he : Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha)) (langEquiv sigma recognition f hf n a ha l) =
      ⟨(m : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf)), m.property.2⟩ := by
    apply Subtype.ext
    exact congrArg (fun x : langLower sigma recognition f hf n a ha =>
      (x : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf))) hl
  have hv := congrArg (fun z : ℂˣ => (z : ℂ)) (hY l)
  rw [he] at hv
  have hb := beta_original sigma recognition f hf n a ha l
  rw [hl] at hb
  rw [lowerAlpha, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]
  exact hv.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hb).symm

theorem geometry
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    MatchedPairGeometry
      (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf))
      (carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha)) where
  normal := inferInstance
  centralizer_le := by
    rw [G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f _ A]
    exact bot_le
  factor := CentralInflationSourceR11.factor_of_sup_top _ _
    (G2OriginalLowerGeometryR28.carrier_cover _ (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) rfl)
  lower_proper := by
    rw [intersection sigma recognition f hf n a ha A.order]
    exact lower_lt_normal sigma recognition f hf n a ha hcard

end Feit.G2OriginalCoxeterLowerReturnR29
