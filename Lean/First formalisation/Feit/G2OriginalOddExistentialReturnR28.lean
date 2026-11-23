import Feit.G2OriginalOddLangR28
import Feit.G2OriginalLangPropernessR28
import Feit.G2OriginalOddUpperLowerReturnR28

/-! One original odd G2 Lang witness and one lower line are chosen before
all coefficient automorphisms. Properness and the SAME actual upper return
are composed from accepted conclusions; neither is supplied as an input. -/
noncomputable section
namespace Feit.G2OriginalOddExistentialReturnR28
open CyclicNormCarrier G2OriginalOddLangR28 G2OriginalOddUpperLowerReturnR28
open G2PrincipalMultiplicityCyclicExtensionR28

section PointGroup
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
  (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
    (Nat.mul_pos (by decide) hf)) = 2 * f)
  (hq : 1 < (3 : ℚ) ^ f)

/-- Output only: the same proper carrier and line serve every prescribed tau. -/
def oddReturnProperties : Prop :=
  carrierProperties sigma recognition f hf a ha ∧
  carrier (langLower sigma recognition f hf a ha)
    (langElement sigma recognition f hf a ha) < ⊤ ∧
  ∃ Y : carrier (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha) →* ℂˣ,
    (∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf a ha)
        (langElement sigma recognition f hf a ha)) (langEquiv sigma recognition f hf a ha l)) =
          G2OriginalFixedSixR28.originalLambda sigma recognition l) ∧
    (Y (generator (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha)) : ℂ) = Complex.I ∧
    ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) →
      ∃ delta : ℂ ≃+* ℂ,
        (∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) ∧
        LinearCharacterGalois.coefficient tau Y =
          ((returnLine ((3 : ℚ) ^ f) hq
            (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))
            f horder true delta).comp
              ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f)
                (Nat.mul_pos (by decide) hf))).comp
                  (carrier (langLower sigma recognition f hf a ha)
                    (langElement sigma recognition f hf a ha)).subtype)) * Y

theorem oddReturnProperties_proof (hodd : Odd f)
    (hcard : Nat.card (EndomorphismFixedPeriodR11.fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    oddReturnProperties sigma recognition f hf a ha horder hq := by
  obtain ⟨Y, ⟨hY, hYI⟩, _⟩ := (same_carrier_line sigma recognition f hf a ha hodd horder).2
  refine ⟨carrierProperties_proof sigma recognition f hf a ha hodd horder,
    G2OriginalLangPropernessR28.carrier_lt_top sigma recognition f hf a ha hcard hodd horder,
    Y, hY, hYI, ?_⟩
  intro tau hfixK
  exact exists_same_upper_return sigma recognition f hf a ha horder hq Y hY hYI hodd tau hfixK
end PointGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_odd_return
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) 1 ≃*
      MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f) (hodd : Odd f)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism
      (pointEnd L sigma) (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f)
    (hq : 1 < (3 : ℚ) ^ f)
    (hcard : Nat.card (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1)) :
    letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) (2 * f)) :=
      FiniteModelLangGeneralWitnessR11.fixed_finite
        (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f)
          (Nat.mul_pos (by decide) hf)
    ∃ a : base L ⟶ G.X,
    ∃ ha : a⁻¹ * (pointEnd L sigma)^[2 * f] a =
      (G2OriginalFixedSixR28.originalV (pointEnd L sigma) recognition : base L ⟶ G.X)⁻¹,
      oddReturnProperties (pointEnd L sigma) recognition f hf a ha horder hq := by
  letI : Finite (EndomorphismFixedPeriodR11.fixed (pointEnd L sigma) (2 * f)) :=
    FiniteModelLangGeneralWitnessR11.fixed_finite
      (F := F) (L := L) (G := G) (sigma := sigma) hFinite hDomain (2 * f)
        (Nat.mul_pos (by decide) hf)
  obtain ⟨a, ha, _⟩ := exists_original_odd_carrier F L G sigma hLang hFinite hDomain
    recognition f hf hodd horder
  exact ⟨a, ha, oddReturnProperties_proof (pointEnd L sigma) recognition f hf a ha
    horder hq hodd hcard⟩

end Feit.G2OriginalOddExistentialReturnR28
