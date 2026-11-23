import Feit.F4OriginalCoxeterLowerR30

/-! The rational-cuspidal minus case uses the literal fourth power of the
original fixed order-eight element. The same root alpha is retained by the
Lang carrier and every coefficient response, independently of the parity of f. -/
noncomputable section
namespace Feit.F4RationalCuspidalLowerR31
open EndomorphismFixedPeriodR11 F4CoxeterCyclicLowerR30
open F4OriginalCoxeterLowerR30
open scoped IsMulCommutative

theorem original_eighth_line {X : Type*} [Group X] (sigma : X →* X)
    (z : fixed sigma 1) (hz : orderOf z = 8) :
    let L0 := F4OriginalFixedEightR30.lower sigma z
    letI := originalFinite sigma z 8 hz (by decide)
    ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 8 ∧
      ∃ n : L0, (n : X) = (z : X) ^ 4 ∧ (lambda n : ℂ) = -1 := by
  let L0 := F4OriginalFixedEightR30.lower sigma z
  letI := originalFinite sigma z 8 hz (by decide)
  let g : L0 := ⟨(z : X), Subgroup.mem_zpowers (z : X)⟩
  have hg : ∀ l : L0, l ∈ Subgroup.zpowers g := by
    intro l
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp l.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩
  let lambda := CyclicComplexPairingR3.primitiveCharacter g hg
  have hb := CyclicComplexPairingR3.primitiveCharacter_injective g hg
  have hcard : Nat.card L0 = 8 := original_card sigma z 8 hz
  have hv : lambda g = CyclicComplexPairingR3.complexRoot 8 := by
    simpa only [lambda, CyclicComplexPairingR3.primitiveCharacter_generator, hcard]
  have hp : IsPrimitiveRoot (lambda g : ℂ) 8 := by
    rw [hv]
    exact IsPrimitiveRoot.coe_units_iff.mpr
      (CyclicComplexPairingR3.complexRoot_primitive 8 (by decide))
  have hn : (lambda (g ^ 4) : ℂ) = -1 := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact (IsPrimitiveRoot.pow (by decide : 0 < 8) hp (by decide : 8 = 4 * 2)).eq_neg_one_of_two_right
  refine ⟨lambda, hb, ?_, g ^ 4, rfl, hn⟩
  simpa only [hcard] using FaithfulCyclicCharacterExtensionR12.faithful_field lambda hb

private theorem minus_lower_over_points {X : Type*} [Group X] (sigma : X →* X)
    (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed sigma (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    (z : fixed sigma 1) (hz : orderOf z = 8)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = (-1 : ℂ))
    (hLangPoint : ∀ n : F4OriginalFixedEightR30.lower sigma z,
      ∃ a : X, a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹) :
    let L0 := F4OriginalFixedEightR30.lower sigma z
    let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
    letI := originalFinite sigma z 8 hz (by decide)
    ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 8 ∧
      ∃ n : L0, (n : X) = (z : X) ^ 4 ∧
      (lambda n : ℂ) = (-1 : ℂ) ∧
      ∃ a : X,
      ∃ ha : a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹,
      ∃ Y : carrier sigma f hr L0 hL0 n a ha →* ℂˣ,
        (∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
          (lower sigma f hr L0 hL0 n a ha)
          (element sigma f hr L0 hL0 n a ha))
            (lowerEquiv sigma f hr L0 hL0 n a ha l)) = lambda l) ∧
        (Y (CyclicNormCarrier.generator (lower sigma f hr L0 hL0 n a ha)
          (element sigma f hr L0 hL0 n a ha)) : ℂ) = (alpha : cyclotomicClosure) ∧
        (lowerCharacter sigma f hr L0 hL0 n a ha A lambda).field =
          cyclotomicField 8 ∧
        Nonempty (MatchedPairGeometry (LangCarrierGeometryR11.normal sigma (2 * f) hr)
          (carrier sigma f hr L0 hL0 n a ha)) ∧
        ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
          (∀ c : cyclotomicClosure, (c : ℂ) ∈ cyclotomicField 8 → tau c = c) →
          ∀ ell : LangCarrierGeometryR11.Ambient sigma (2 * f) hr ⧸
            LangCarrierGeometryR11.normal sigma (2 * f) hr →* ℂˣ,
          (ell (CyclicAutomorphismAmbient.generator (automorphism sigma (2 * f) hr)) : ℂ) =
            ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) →
          LinearCharacterGalois.coefficient tau Y =
            (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma
              (2 * f) hr)).comp (carrier sigma f hr L0 hL0 n a ha).subtype)) * Y := by
  let L0 := F4OriginalFixedEightR30.lower sigma z
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
  letI := originalFinite sigma z 8 hz (by decide)
  have hcard : Nat.card L0 = 8 := original_card sigma z 8 hz
  have hvalues : ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 8 ∧
      ∃ n : L0, (n : X) = (z : X) ^ 4 ∧ (lambda n : ℂ) = -1 :=
    original_eighth_line (X := X) sigma z hz
  obtain ⟨lambda, hb, hfield, n, hnval, hn⟩ := hvalues
  obtain ⟨a, ha⟩ := hLangPoint n
  obtain ⟨Y, hY, _⟩ := (LangCarrierSourceR11.source_carrier sigma (2 * f) hr
    L0 hL0 n a ha A.order lambda (alpha : cyclotomicClosure) (halpha.trans hn.symm)).2
  refine ⟨lambda, hb, hfield, n, hnval, hn, a, ha, Y, hY.1, hY.2, ?_, ?_, ?_⟩
  · simpa only [hcard] using
      lowerCharacter_field sigma f hr L0 hL0 n a ha A lambda hb
  · exact ⟨geometry sigma f hr L0 hL0 n a ha A (by rw [hcard]; decide)⟩
  · intro tau hfix ell hell
    apply same_line_return sigma f hr L0 hL0 n a ha A lambda hb Y hY.1
      alpha hY.2 tau _ ell hell
    simpa only [hcard] using hfix

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_minus_lower
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 8)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = (-1 : ℂ)) :
    let L0 := F4OriginalFixedEightR30.lower (pointEnd L sigma) z
    let hL0 := F4OriginalFixedEightR30.lower_fixed (pointEnd L sigma) z
    letI := originalFinite (pointEnd L sigma) z 8 hz (by decide)
    ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField 8 ∧
      ∃ n : L0, (n : base L ⟶ G.X) = (z : base L ⟶ G.X) ^ 4 ∧
      (lambda n : ℂ) = (-1 : ℂ) ∧
      ∃ a : base L ⟶ G.X,
      ∃ ha : a⁻¹ * (pointEnd L sigma)^[2 * f] a = (n : base L ⟶ G.X)⁻¹,
      ∃ Y : carrier (pointEnd L sigma) f hr L0 hL0 n a ha →* ℂˣ,
        (∀ l : L0, Y (Subgroup.inclusion (CyclicNormCarrier.le_carrier
          (lower (pointEnd L sigma) f hr L0 hL0 n a ha)
          (element (pointEnd L sigma) f hr L0 hL0 n a ha))
            (lowerEquiv (pointEnd L sigma) f hr L0 hL0 n a ha l)) = lambda l) ∧
        (Y (CyclicNormCarrier.generator (lower (pointEnd L sigma) f hr L0 hL0 n a ha)
          (element (pointEnd L sigma) f hr L0 hL0 n a ha)) : ℂ) = (alpha : cyclotomicClosure) ∧
        (lowerCharacter (pointEnd L sigma) f hr L0 hL0 n a ha A lambda).field =
          cyclotomicField 8 ∧
        Nonempty (MatchedPairGeometry (LangCarrierGeometryR11.normal (pointEnd L sigma) (2 * f) hr)
          (carrier (pointEnd L sigma) f hr L0 hL0 n a ha)) ∧
        ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
          (∀ c : cyclotomicClosure, (c : ℂ) ∈ cyclotomicField 8 → tau c = c) →
          ∀ ell : LangCarrierGeometryR11.Ambient (pointEnd L sigma) (2 * f) hr ⧸
            LangCarrierGeometryR11.normal (pointEnd L sigma) (2 * f) hr →* ℂˣ,
          (ell (CyclicAutomorphismAmbient.generator (automorphism (pointEnd L sigma) (2 * f) hr)) : ℂ) =
            ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) →
          LinearCharacterGalois.coefficient tau Y =
            (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal (pointEnd L sigma)
              (2 * f) hr)).comp (carrier (pointEnd L sigma) f hr L0 hL0 n a ha).subtype)) * Y := by
  exact minus_lower_over_points (X := base L ⟶ G.X) (pointEnd L sigma) f hr A z hz
    alpha halpha (fun n => FiniteModelLangGeneralWitnessR11.exists_lang_witness
      (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain (2 * f) hr
      (n : base L ⟶ G.X))

end Feit.F4RationalCuspidalLowerR31
