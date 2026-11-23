import Feit.G2OriginalLowerGeometryR28
import Feit.G2OriginalPrincipalUpperR28
import Feit.CentralInflationMatchedPairR11

/-! The actual odd true-label G2 matched pair. The SAME Lang lower line
and actual upper character are fixed before coefficient automorphisms.
Only the precise finite-group Brauer realization inputs supply models;
common quotient returns and both intertwining matrices are deductions. -/
noncomputable section
namespace Feit.G2OriginalOddMatchedPairR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CyclicNormCarrier G2OriginalOddLangR28
open G2OriginalPrincipalUpperR28 G2OriginalLowerGeometryR28

def linearIrr {J : Type*} [Group J] (Y : J →* ℂˣ) : Irr J :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)

theorem linearIrr_value {J : Type*} [Group J] (Y : J →* ℂˣ) (g : J) :
    linearIrr Y g = (Y g : ℂ) :=
  OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y g

theorem linear_galois_twist {J : Type*} [Group J] [Finite J]
    (Y t : J →* ℂˣ) (hB : BrauerRealisationInput J)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (he : LinearCharacterGalois.coefficient tau Y = t * Y) :
    Irr.galoisConjugate hB tau (linearIrr Y) = (linearIrr Y).twist t := by
  apply Irr.ext
  intro g
  have hc : (linearIrr Y).closureValue g = (LinearCharacterGalois.closure Y g : cyclotomicClosure) := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, linearIrr_value, LinearCharacterGalois.closure_coe]
  rw [Irr.galoisConjugate_apply, hc, Irr.twist_apply, linearIrr_value]
  have hv := congrArg (fun Z : J →* ℂˣ => (Z g : ℂ)) he
  simpa only [LinearCharacterGalois.coefficient_coe, MonoidHom.mul_apply, Units.val_mul] using hv

section PointGroup
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f (Nat.mul_pos (by decide) hf))
  (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
  (R : PrimitiveRecognition sigma f (Nat.mul_pos (by decide) hf) D hq)

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "hr" => Nat.mul_pos (by decide) hf

def upper : Irr (Ambient phi) :=
  Irr.ofOrdinary ((upperCharacter sigma f hr D hq A R true).realization.pullbackOfEquiv
    A.equivalence)

theorem upper_value (g : Ambient phi) : upper sigma f hf D hq A R g =
    upperCharacter sigma f hr D hq A R true (A.equivalence g) :=
  congrFun (Irr.realization_character (upperCharacter sigma f hr D hq A R true)) _

theorem upper_normal (g : fixed sigma (2 * f)) :
    upper sigma f hf D hq A R (SemidirectProduct.inl g) = R.character (.inr true) g := by
  rw [upper_value, A.normal_value, upperCharacter_inner]

theorem upper_galois_return (hB : BrauerRealisationInput (Ambient phi))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) :
    Irr.galoisConjugate hB tau (upper sigma f hf D hq A R) =
      (upper sigma f hf D hq A R).twist
        ((G2PrincipalMultiplicityCyclicExtensionR28.returnLine ((3 : ℚ) ^ f) hq
          phi f A.order true delta).comp (QuotientGroup.mk' (normal phi))) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply, Irr.twist_apply]
  calc
    (tau ((upper sigma f hf D hq A R).closureValue g) : ℂ) =
        delta (upper sigma f hf D hq A R g) := by
      rw [← hagree, Irr.closureValue_coe]
    _ = _ := by
      rw [upper_value, upperCharacter_coefficient_return]
      simp only [quotientReturn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

variable (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  (hodd : Odd f)
  (hcard : Nat.card (fixed sigma (2 * f)) =
    (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))

local notation "M" => langLower sigma recognition f hf a ha
local notation "h" => langElement sigma recognition f hf a ha
local notation "H" => carrier M h

include A hodd hcard in
theorem matched_of_same_line (Y : H →* ℂˣ)
    (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
      Y (Subgroup.inclusion (le_carrier M h) (langEquiv sigma recognition f hf a ha l)) =
        G2OriginalFixedSixR28.originalLambda sigma recognition l)
    (hYI : (Y (CyclicNormCarrier.generator M h) : ℂ) = Complex.I)
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      (R.character (.inr true)).realization ⊤) := by
  let Z := upper sigma f hf D hq A R
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := (R.character (.inr true)).realization.pullbackOfEquiv (normalEquiv phi).symm
  let alpha := oddAlpha sigma recognition f hf A a ha hodd
  let geo := odd_geometry sigma recognition f hf A a ha hodd hcard
  have hR : ∀ n : normal phi, (R0.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          Z.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise Z.realization).affords _
      _ = Z (SemidirectProduct.inl g) := congrFun Z.realization_character _
      _ = R.character (.inr true) g := upper_normal sigma f hf D hq A R g
      _ = theta.character (normalEquiv phi g) := by
        change R.character (.inr true) g =
          (R.character (.inr true)).realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    exact ((hBH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans
          (odd_lower_trace sigma recognition f hf A a ha hodd Y hY m)))
  have hc (d : Subgroup.centralizer (normal phi : Set (Ambient phi))) : (d : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A]
    exact d.property
  let P : CyclotomicMatchedPairData (normal phi) H theta (conjugationImage (normal phi)) :=
    cyclotomicMatchedPairOfRepresentations (normal phi) H theta alpha geo R0 T0 hR hT
      (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
      (by intro d v; rw [hc d, map_one]; simp)
      (by
        intro d v
        have hd : (⟨(d : Ambient phi), geo.centralizer_le d.property⟩ : H) = 1 := Subtype.ext (hc d)
        rw [hd, map_one]
        simp)
      (by
        intro tau hfix
        have hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z := by
          simpa only [alpha, oddAlpha_field, FixesFieldInCyclotomicClosure] using hfix
        obtain ⟨delta, hagree, hline⟩ :=
          G2OriginalOddUpperLowerReturnR28.exists_same_upper_return
            sigma recognition f hf a ha A.order hq Y hY hYI hodd tau hfixK
        let ell := G2PrincipalMultiplicityCyclicExtensionR28.returnLine
          ((3 : ℚ) ^ f) hq phi f A.order true delta
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr Y) hBA hBH tau ell
          (upper_galois_return sigma f hf D hq A R hBA tau delta hagree)
          (linear_galois_twist Y
            (ell.comp ((QuotientGroup.mk' (normal phi)).comp (H).subtype)) hBH tau hline)
        exact ⟨Q⟩)
  exact ⟨{
    ambient := Ambient phi
    normal := normal phi
    lower := H
    normalEquiv := (normalEquiv phi).symm
    actionGroup := conjugationImage (normal phi)
    pair := P
    action_image := G2OriginalFaithfulAmbientR28.action_image sigma f hr A
  }⟩

end PointGroup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem exists_original_odd_matched
    (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f) (hodd : Odd f)
    [Fintype (fixed (pointEnd L sigma) (2 * f))]
    (D : FlagGeometry (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      (R.character (.inr true)).realization ⊤) := by
  obtain ⟨a, ha, hprop⟩ := G2OriginalOddExistentialReturnR28.exists_original_odd_return
    F L G sigma hLang hFinite hDomain recognition f hf hodd A.order hq hcard
  obtain ⟨Y, hY, hYI, _⟩ := hprop.2.2
  exact matched_of_same_line (pointEnd L sigma) recognition f hf D hq A R
    a ha hodd hcard Y hY hYI hBA (hBH _)

end Feit.G2OriginalOddMatchedPairR28
