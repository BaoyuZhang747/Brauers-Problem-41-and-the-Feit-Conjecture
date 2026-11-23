import Feit.G2OriginalFixedSixR28
import Feit.FiniteModelLangGeneralCarrierR11

/-! The original odd-f G2 lower carrier. The registered general Lang and
finite-fixed inputs keep their actual finite-model Domain. One Lang witness
is constructed for the same original v, and its line has the prescribed I
value. Recognition and the exact restricted automorphism order stay explicit. -/

noncomputable section
namespace Feit.G2OriginalOddLangR28

attribute [local instance] G2OriginalFixedSixR28.lower_commutative

theorem imaginary_power (f : ℕ) (hodd : Odd f) : Complex.I ^ (2 * f) = -1 := by
  rw [pow_mul, Complex.I_sq, hodd.neg_one_pow]

section PointGroup
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)

abbrev langLower :=
  LangCarrierGeometryR11.lower sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition)
    (G2OriginalFixedSixR28.originalV sigma recognition) a ha

abbrev langElement :=
  LangCarrierGeometryR11.element sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition)
    (G2OriginalFixedSixR28.originalV sigma recognition) a ha

abbrev langEquiv : G2OriginalFixedSixR28.lower sigma recognition ≃*
    langLower sigma recognition f hf a ha :=
  LangCarrierGeometryR11.lowerEquiv sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition)
    (G2OriginalFixedSixR28.originalV sigma recognition) a ha

def beta : langLower sigma recognition f hf a ha →* ℂˣ :=
  (G2OriginalFixedSixR28.originalLambda sigma recognition).comp
    (langEquiv sigma recognition f hf a ha).symm.toMonoidHom

theorem langLower_card : Nat.card (langLower sigma recognition f hf a ha) = 6 := by
  rw [← Nat.card_congr (langEquiv sigma recognition f hf a ha).toEquiv]
  exact G2OriginalFixedSixR28.lower_card sigma recognition

theorem beta_injective : Function.Injective (beta sigma recognition f hf a ha) :=
  (G2OriginalFixedSixR28.originalLambda_injective sigma recognition).comp
    (langEquiv sigma recognition f hf a ha).symm.injective

theorem beta_field :
    characterField (fun l => (beta sigma recognition f hf a ha l : ℂ)) = cyclotomicField 3 := by
  exact (characterField_comp_eq_of_surjective
    (fun l => (G2OriginalFixedSixR28.originalLambda sigma recognition l : ℂ))
    (langEquiv sigma recognition f hf a ha).symm
    (langEquiv sigma recognition f hf a ha).symm.surjective).trans
      (G2OriginalFixedSixR28.originalLambda_field sigma recognition)

theorem beta_original (l : G2OriginalFixedSixR28.lower sigma recognition) :
    beta sigma recognition f hf a ha (langEquiv sigma recognition f hf a ha l) =
      G2OriginalFixedSixR28.originalLambda sigma recognition l := by
  change G2OriginalFixedSixR28.originalLambda sigma recognition
    ((langEquiv sigma recognition f hf a ha).symm
      (langEquiv sigma recognition f hf a ha l)) = _
  rw [MulEquiv.symm_apply_apply]

theorem same_carrier_line [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (hodd : Odd f)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    (CyclicNormCarrier.carrier (langLower sigma recognition f hf a ha)
        (langElement sigma recognition f hf a ha) ⊓
      LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) =
        langLower sigma recognition f hf a ha) ∧
    ∃! Y : CyclicNormCarrier.carrier (langLower sigma recognition f hf a ha)
        (langElement sigma recognition f hf a ha) →* ℂˣ,
      (∀ l : G2OriginalFixedSixR28.lower sigma recognition,
        Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
          (langLower sigma recognition f hf a ha) (langElement sigma recognition f hf a ha))
          (langEquiv sigma recognition f hf a ha l)) =
            G2OriginalFixedSixR28.originalLambda sigma recognition l) ∧
      (Y (CyclicNormCarrier.generator (langLower sigma recognition f hf a ha)
        (langElement sigma recognition f hf a ha)) : ℂ) = Complex.I := by
  apply LangCarrierSourceR11.source_carrier sigma (2 * f) (Nat.mul_pos (by decide) hf)
    (G2OriginalFixedSixR28.lower sigma recognition)
    (G2OriginalFixedSixR28.lower_fixed sigma recognition)
    (G2OriginalFixedSixR28.originalV sigma recognition) a ha horder
    (G2OriginalFixedSixR28.originalLambda sigma recognition) Complex.I
  rw [imaginary_power f hodd, G2OriginalFixedSixR28.originalLambda_v]

def carrierProperties [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))] : Prop :=
  let M := langLower sigma recognition f hf a ha
  let h := langElement sigma recognition f hf a ha
  h.left.val = a * (sigma a)⁻¹ ∧
  h.right = CyclicAutomorphismAmbient.generatorAut
    (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) ∧
  M ≤ LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) ∧
  h ∈ Subgroup.centralizer (M : Set (LangCarrierGeometryR11.Ambient
    sigma (2 * f) (Nat.mul_pos (by decide) hf))) ∧
  h ^ (2 * f) = (langEquiv sigma recognition f hf a ha
    (G2OriginalFixedSixR28.originalV sigma recognition) :
      LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf)) ∧
  Nat.card M = 6 ∧
  Function.Injective (beta sigma recognition f hf a ha) ∧
  characterField (fun l => (beta sigma recognition f hf a ha l : ℂ)) =
    cyclotomicField 3 ∧
  (CyclicNormCarrier.carrier M h ⊓
    LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) = M) ∧
  ∃! Y : CyclicNormCarrier.carrier M h →* ℂˣ,
    (∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier M h)
        (langEquiv sigma recognition f hf a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l) ∧
    (Y (CyclicNormCarrier.generator M h) : ℂ) = Complex.I

theorem carrierProperties_proof [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (hodd : Odd f)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
      (Nat.mul_pos (by decide) hf)) = 2 * f) :
    carrierProperties sigma recognition f hf a ha := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, langLower_card sigma recognition f hf a ha,
    beta_injective sigma recognition f hf a ha, beta_field sigma recognition f hf a ha, ?_⟩
  · exact LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _
  · exact LangCarrierGeometryR11.element_centralizes _ _ _ _ _ _ _ _
  · exact LangCarrierGeometryR11.element_power _ _ _ _ _ _ _ _
  · exact same_carrier_line sigma recognition f hf a ha hodd horder
end PointGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_odd_carrier
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) 1 ≃*
      MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f) (hodd : Odd f)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism
      (pointEnd L sigma) (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) (2 * f)) :=
      FiniteModelLangGeneralWitnessR11.fixed_finite
        (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f) (Nat.mul_pos (by decide) hf)
    ∃ a : base L ⟶ G.X,
    ∃ ha : a⁻¹ * (pointEnd L sigma)^[2 * f] a =
      (G2OriginalFixedSixR28.originalV (pointEnd L sigma) recognition : base L ⟶ G.X)⁻¹,
      carrierProperties (pointEnd L sigma) recognition f hf a ha := by
  letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) (2 * f)) :=
    FiniteModelLangGeneralWitnessR11.fixed_finite
      (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f)
        (Nat.mul_pos (by decide) hf)
  have hw : ∃ a : base L ⟶ G.X,
      a⁻¹ * (pointEnd L sigma)^[2 * f] a =
        (G2OriginalFixedSixR28.originalV (pointEnd L sigma) recognition : base L ⟶ G.X)⁻¹ :=
    FiniteModelLangGeneralWitnessR11.exists_lang_witness
      (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain (2 * f)
        (Nat.mul_pos (by decide) hf)
      (G2OriginalFixedSixR28.originalV (pointEnd L sigma) recognition : base L ⟶ G.X)
  obtain ⟨a, ha⟩ := hw
  exact ⟨a, ha, carrierProperties_proof (pointEnd L sigma) recognition f hf a ha hodd horder⟩

end Feit.G2OriginalOddLangR28
