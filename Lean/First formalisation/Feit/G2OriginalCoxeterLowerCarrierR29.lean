import Feit.G2OriginalLowerGeometryR28

/-! The original C6 Lang lower carrier for the three Coxeter cuspidals.
The element n is chosen from the actual v,z,z²; one genuine Lang witness
and one line use the prescribed upper normalization root alpha. All lower
field, intersection and properness conclusions are derived. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalCoxeterLowerCarrierR29
open EndomorphismFixedPeriodR11 CyclicNormCarrier

attribute [local instance] G2OriginalFixedSixR28.lower_commutative

theorem exists_source_element {X : Type*} [Group X] (sigma : X →* X)
    (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (xi : ℂ)
    (hxi : xi = -1 ∨ xi = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
      xi = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2) (k : ℕ) :
    ∃ n : G2OriginalFixedSixR28.lower sigma recognition,
      (G2OriginalFixedSixR28.originalLambda sigma recognition n : ℂ) = xi ^ k := by
  rcases hxi with rfl | rfl | rfl
  · refine ⟨G2OriginalFixedSixR28.originalV sigma recognition ^ k, ?_⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, G2OriginalFixedSixR28.originalLambda_v]
  · refine ⟨G2OriginalFixedSixR28.originalZ sigma recognition ^ k, ?_⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, G2OriginalFixedSixR28.originalLambda_z]
  · refine ⟨(G2OriginalFixedSixR28.originalZ sigma recognition ^ 2) ^ k, ?_⟩
    simp only [map_pow, Units.val_pow_eq_pow_val, G2OriginalFixedSixR28.originalLambda_z]

section PointGroup
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (n : G2OriginalFixedSixR28.lower sigma recognition) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹)

abbrev langLower := LangCarrierGeometryR11.lower sigma (2 * f) (Nat.mul_pos (by decide) hf)
  (G2OriginalFixedSixR28.lower sigma recognition)
  (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha

abbrev langElement := LangCarrierGeometryR11.element sigma (2 * f) (Nat.mul_pos (by decide) hf)
  (G2OriginalFixedSixR28.lower sigma recognition)
  (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha

abbrev langEquiv : G2OriginalFixedSixR28.lower sigma recognition ≃*
    langLower sigma recognition f hf n a ha :=
  LangCarrierGeometryR11.lowerEquiv sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha

def beta : langLower sigma recognition f hf n a ha →* ℂˣ :=
  (G2OriginalFixedSixR28.originalLambda sigma recognition).comp
    (langEquiv sigma recognition f hf n a ha).symm.toMonoidHom

theorem langLower_card : Nat.card (langLower sigma recognition f hf n a ha) = 6 := by
  rw [← Nat.card_congr (langEquiv sigma recognition f hf n a ha).toEquiv]
  exact G2OriginalFixedSixR28.lower_card sigma recognition

theorem beta_injective : Function.Injective (beta sigma recognition f hf n a ha) :=
  (G2OriginalFixedSixR28.originalLambda_injective sigma recognition).comp
    (langEquiv sigma recognition f hf n a ha).symm.injective

theorem beta_field : characterField (fun l => (beta sigma recognition f hf n a ha l : ℂ)) =
    cyclotomicField 3 :=
  (characterField_comp_eq_of_surjective
    (fun l => (G2OriginalFixedSixR28.originalLambda sigma recognition l : ℂ))
    (langEquiv sigma recognition f hf n a ha).symm
    (langEquiv sigma recognition f hf n a ha).symm.surjective).trans
      (G2OriginalFixedSixR28.originalLambda_field sigma recognition)

theorem beta_original (l : G2OriginalFixedSixR28.lower sigma recognition) :
    beta sigma recognition f hf n a ha (langEquiv sigma recognition f hf n a ha l) =
      G2OriginalFixedSixR28.originalLambda sigma recognition l := by
  change G2OriginalFixedSixR28.originalLambda sigma recognition
    ((langEquiv sigma recognition f hf n a ha).symm
      (langEquiv sigma recognition f hf n a ha l)) = _
  rw [MulEquiv.symm_apply_apply]

theorem lower_lt_normal
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    langLower sigma recognition f hf n a ha <
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _, ?_⟩
  intro he
  have hcM := langLower_card sigma recognition f hf n a ha
  have hcN : Nat.card (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1) :=
    (Nat.card_congr (CyclicAutomorphismAmbient.normalEquiv
      (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))).toEquiv).symm.trans hcard
  rw [he, hcN] at hcM
  have hgt := G2OriginalLangPropernessR28.order_polynomial_large f hf
  omega

theorem same_carrier_line [Finite (fixed sigma (2 * f))]
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (alpha : ℂ) (halpha : alpha ^ (2 * f) =
      (G2OriginalFixedSixR28.originalLambda sigma recognition n : ℂ)) :
    (carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) ⊓
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) =
        langLower sigma recognition f hf n a ha) ∧
    ∃! Y : carrier (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha) →* ℂˣ,
      (∀ l : G2OriginalFixedSixR28.lower sigma recognition,
        Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
          (langElement sigma recognition f hf n a ha))
          (langEquiv sigma recognition f hf n a ha l)) =
            G2OriginalFixedSixR28.originalLambda sigma recognition l) ∧
      (Y (generator (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha)) : ℂ) = alpha :=
  LangCarrierSourceR11.source_carrier sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha horder
    (G2OriginalFixedSixR28.originalLambda sigma recognition) alpha halpha

theorem carrier_lt_top [Finite (fixed sigma (2 * f))]
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hi := LangCarrierGeometryR11.carrier_intersection sigma (2 * f)
    (Nat.mul_pos (by decide) hf) (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition) n a ha horder
  change carrier (langLower sigma recognition f hf n a ha)
    (langElement sigma recognition f hf n a ha) ⊓ _ = _ at hi
  rw [htop, top_inf_eq] at hi
  exact (ne_of_lt (lower_lt_normal sigma recognition f hf n a ha hcard)) hi.symm

/-- Output only: this actual carrier and unique line use the prescribed root. -/
def carrierProperties [Finite (fixed sigma (2 * f))] (alpha : ℂ) : Prop :=
  Nat.card (langLower sigma recognition f hf n a ha) = 6 ∧
  Function.Injective (beta sigma recognition f hf n a ha) ∧
  characterField (fun l => (beta sigma recognition f hf n a ha l : ℂ)) = cyclotomicField 3 ∧
  carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) < ⊤ ∧
  (carrier (langLower sigma recognition f hf n a ha) (langElement sigma recognition f hf n a ha) ⊓
    LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) =
      langLower sigma recognition f hf n a ha) ∧
  ∃! Y : carrier (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha) →* ℂˣ,
    (∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf n a ha)
        (langElement sigma recognition f hf n a ha))
        (langEquiv sigma recognition f hf n a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l) ∧
    (Y (generator (langLower sigma recognition f hf n a ha)
      (langElement sigma recognition f hf n a ha)) : ℂ) = alpha

theorem carrierProperties_proof [Finite (fixed sigma (2 * f))]
    (horder : orderOf (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (alpha : ℂ) (halpha : alpha ^ (2 * f) =
      (G2OriginalFixedSixR28.originalLambda sigma recognition n : ℂ)) :
    carrierProperties sigma recognition f hf n a ha alpha :=
  ⟨langLower_card sigma recognition f hf n a ha,
    beta_injective sigma recognition f hf n a ha, beta_field sigma recognition f hf n a ha,
    carrier_lt_top sigma recognition f hf n a ha horder hcard,
    same_carrier_line sigma recognition f hf n a ha horder alpha halpha⟩
end PointGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_coxeter_carrier
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f)
    (horder : orderOf (automorphism (pointEnd L sigma) (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (xi : ℂ)
    (hxi : xi = -1 ∨ xi = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
      xi = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = xi ^ (f + 1)) :
    letI : Finite (fixed (pointEnd L sigma) (2 * f)) :=
      FiniteModelLangGeneralWitnessR11.fixed_finite
        (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f)
        (Nat.mul_pos (by decide) hf)
    ∃ n : G2OriginalFixedSixR28.lower (pointEnd L sigma) recognition,
      (G2OriginalFixedSixR28.originalLambda (pointEnd L sigma) recognition n : ℂ) = xi ^ (f + 1) ∧
      ∃ a : base L ⟶ G.X,
      ∃ ha : a⁻¹ * (pointEnd L sigma)^[2 * f] a = (n : base L ⟶ G.X)⁻¹,
        carrierProperties (pointEnd L sigma) recognition f hf n a ha (alpha : cyclotomicClosure) := by
  letI : Finite (fixed (pointEnd L sigma) (2 * f)) :=
    FiniteModelLangGeneralWitnessR11.fixed_finite
      (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f)
      (Nat.mul_pos (by decide) hf)
  obtain ⟨n, hn⟩ := exists_source_element (pointEnd L sigma) recognition xi hxi (f + 1)
  obtain ⟨a, ha⟩ := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain (2 * f)
    (Nat.mul_pos (by decide) hf) (n : base L ⟶ G.X)
  exact ⟨n, hn, a, ha, carrierProperties_proof (pointEnd L sigma) recognition f hf n a ha
    horder hcard (alpha : cyclotomicClosure) (halpha.trans hn.symm)⟩

end Feit.G2OriginalCoxeterLowerCarrierR29
