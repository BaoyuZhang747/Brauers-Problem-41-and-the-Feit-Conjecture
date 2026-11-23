import Feit.F4CoxeterCyclicLowerR30
import Feit.F4OriginalFixedEightR30

/-! Choose the original Coxeter lower data once, before all coefficient maps.
The source element has order8 or12 in the SAME fixed subgroup. Its faithful
line and the required n, genuine Lang witness and Y are all constructed. -/
noncomputable section
namespace Feit.F4OriginalCoxeterLowerR30
open EndomorphismFixedPeriodR11 F4CoxeterCyclicLowerR30
open scoped IsMulCommutative

theorem original_card {X : Type*} [Group X] (sigma : X →* X)
    (z : fixed sigma 1) (m : ℕ) (hz : orderOf z = m) :
    Nat.card (F4OriginalFixedEightR30.lower sigma z) = m := by
  rw [F4OriginalFixedEightR30.lower, Nat.card_zpowers, Subgroup.orderOf_coe, hz]

def originalFinite {X : Type*} [Group X] (sigma : X →* X)
    (z : fixed sigma 1) (m : ℕ) (hz : orderOf z = m) (hm : m ≠ 0) :
    Finite (F4OriginalFixedEightR30.lower sigma z) :=
  Nat.finite_of_card_ne_zero (by rw [original_card sigma z m hz]; exact hm)

private theorem select_original_values {X : Type*} [Group X] (sigma : X →* X)
    (z : fixed sigma 1) (m : ℕ) (hz : orderOf z = m) (hm : m ≠ 0)
    (xi : ℂ) (hxi : xi ^ m = 1) (k : ℕ) :
    letI : Finite (F4OriginalFixedEightR30.lower sigma z) := originalFinite sigma z m hz hm
    ∃ lambda : F4OriginalFixedEightR30.lower sigma z →* ℂˣ,
      Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField m ∧
      ∃ n : F4OriginalFixedEightR30.lower sigma z, (lambda n : ℂ) = xi ^ k := by
  let L0 := F4OriginalFixedEightR30.lower sigma z
  letI : Finite L0 := originalFinite sigma z m hz hm
  have hcard : Nat.card L0 = m := original_card sigma z m hz
  have hpow : xi ^ Nat.card L0 = 1 := by rw [hcard]; exact hxi
  have hvalues : ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField (Nat.card L0) ∧
      ∃ n : L0, (lambda n : ℂ) = xi ^ k :=
    exists_faithful_value (G := L0) xi hpow k
  obtain ⟨lambda, hb, hfield, n, hn⟩ := hvalues
  exact ⟨lambda, hb, by simpa only [hcard] using hfield, n, hn⟩

private theorem lower_over_points {X : Type*} [Group X] (sigma : X →* X)
    (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed sigma (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    (m : ℕ) (hm : 1 < m) (z : fixed sigma 1) (hz : orderOf z = m)
    (xi : ℂ) (hxi : xi ^ m = 1) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = xi ^ (f + 1))
    (hLangPoint : ∀ n : F4OriginalFixedEightR30.lower sigma z,
      ∃ a : X, a⁻¹ * sigma^[2 * f] a = (n : X)⁻¹) :
    let L0 := F4OriginalFixedEightR30.lower sigma z
    let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
    letI := originalFinite sigma z m hz (by omega)
    ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField m ∧
      ∃ n : L0, (lambda n : ℂ) = xi ^ (f + 1) ∧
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
          cyclotomicField m ∧
        Nonempty (MatchedPairGeometry (LangCarrierGeometryR11.normal sigma (2 * f) hr)
          (carrier sigma f hr L0 hL0 n a ha)) ∧
        ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
          (∀ c : cyclotomicClosure, (c : ℂ) ∈ cyclotomicField m → tau c = c) →
          ∀ ell : LangCarrierGeometryR11.Ambient sigma (2 * f) hr ⧸
            LangCarrierGeometryR11.normal sigma (2 * f) hr →* ℂˣ,
          (ell (CyclicAutomorphismAmbient.generator (automorphism sigma (2 * f) hr)) : ℂ) =
            ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) →
          LinearCharacterGalois.coefficient tau Y =
            (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma
              (2 * f) hr)).comp (carrier sigma f hr L0 hL0 n a ha).subtype)) * Y := by
  let L0 := F4OriginalFixedEightR30.lower sigma z
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
  letI := originalFinite sigma z m hz (by omega)
  have hcard : Nat.card L0 = m := original_card sigma z m hz
  have hvalues : ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField m ∧
      ∃ n : L0, (lambda n : ℂ) = xi ^ (f + 1) :=
    select_original_values (X := X) sigma z m hz (by omega)
      xi hxi (f + 1)
  obtain ⟨lambda, hb, hfield, n, hn⟩ := hvalues
  obtain ⟨a, ha⟩ := hLangPoint n
  obtain ⟨Y, hY, _⟩ := (LangCarrierSourceR11.source_carrier sigma (2 * f) hr
    L0 hL0 n a ha A.order lambda (alpha : cyclotomicClosure) (halpha.trans hn.symm)).2
  refine ⟨lambda, hb, ?_, n, hn, a, ha, Y, hY.1, hY.2, ?_, ?_, ?_⟩
  · exact hfield
  · simpa only [hcard] using
      lowerCharacter_field sigma f hr L0 hL0 n a ha A lambda hb
  · exact ⟨geometry sigma f hr L0 hL0 n a ha A (by rw [hcard]; omega)⟩
  · intro tau hfix ell hell
    apply same_line_return sigma f hr L0 hL0 n a ha A lambda hb Y hY.1
      alpha hY.2 tau _ ell hell
    simpa only [hcard] using hfix

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_lower
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
    (m : ℕ) (hm : 1 < m) (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = m)
    (xi : ℂ) (hxi : xi ^ m = 1) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (2 * f) = xi ^ (f + 1)) :
    let L0 := F4OriginalFixedEightR30.lower (pointEnd L sigma) z
    let hL0 := F4OriginalFixedEightR30.lower_fixed (pointEnd L sigma) z
    letI := originalFinite (pointEnd L sigma) z m hz (by omega)
    ∃ lambda : L0 →* ℂˣ, Function.Injective lambda ∧
      characterField (fun l => (lambda l : ℂ)) = cyclotomicField m ∧
      ∃ n : L0, (lambda n : ℂ) = xi ^ (f + 1) ∧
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
          cyclotomicField m ∧
        Nonempty (MatchedPairGeometry (LangCarrierGeometryR11.normal (pointEnd L sigma) (2 * f) hr)
          (carrier (pointEnd L sigma) f hr L0 hL0 n a ha)) ∧
        ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
          (∀ c : cyclotomicClosure, (c : ℂ) ∈ cyclotomicField m → tau c = c) →
          ∀ ell : LangCarrierGeometryR11.Ambient (pointEnd L sigma) (2 * f) hr ⧸
            LangCarrierGeometryR11.normal (pointEnd L sigma) (2 * f) hr →* ℂˣ,
          (ell (CyclicAutomorphismAmbient.generator (automorphism (pointEnd L sigma) (2 * f) hr)) : ℂ) =
            ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) →
          LinearCharacterGalois.coefficient tau Y =
            (ell.comp ((QuotientGroup.mk' (LangCarrierGeometryR11.normal (pointEnd L sigma)
              (2 * f) hr)).comp (carrier (pointEnd L sigma) f hr L0 hL0 n a ha).subtype)) * Y := by
  exact lower_over_points (X := base L ⟶ G.X) (pointEnd L sigma) f hr A m hm z hz
    xi hxi alpha halpha (fun n => FiniteModelLangGeneralWitnessR11.exists_lang_witness
      (F := F) (L := L) (G := G) (sigma := sigma) hLang hDomain (2 * f) hr
      (n : base L ⟶ G.X))

end Feit.F4OriginalCoxeterLowerR30
