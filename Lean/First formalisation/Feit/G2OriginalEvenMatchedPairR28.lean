import Feit.G2OriginalOddMatchedPairR28
import Feit.G2OriginalPrincipalEvenUpperR28
import Feit.G2OriginalEvenUpperLowerReturnR28

/-! The original even-f false-label matched pair uses the extension corrected
once by inverse I and the SAME faithful order-three lower character. The
lower line and both actual cyclotomic models are fixed before every tau. -/
noncomputable section
namespace Feit.G2OriginalEvenMatchedPairR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient CyclicNormCarrier G2OriginalTrivialLowerR28
open G2OriginalPrincipalEvenUpperR28 G2OriginalLowerGeometryR28
open G2OriginalOddMatchedPairR28 (linearIrr linearIrr_value linear_galois_twist)

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f (Nat.mul_pos (by decide) hf))
  (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
  (heven : Even f)
  (R : PrimitiveRecognition sigma f (Nat.mul_pos (by decide) hf) D hq)

local notation "phi" => automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)
local notation "hr" => Nat.mul_pos (by decide) hf
local notation "M" => lower sigma recognition f hf
local notation "h" => element sigma recognition f hf
local notation "H" => carrier M h

def upper : Irr (Ambient phi) :=
  Irr.ofOrdinary ((evenCharacter sigma f hr D hq A heven R).realization.pullbackOfEquiv
    A.equivalence)

theorem upper_value (g : Ambient phi) : upper sigma f hf D hq A heven R g =
    evenCharacter sigma f hr D hq A heven R (A.equivalence g) :=
  congrFun (Irr.realization_character (evenCharacter sigma f hr D hq A heven R)) _

theorem upper_normal (g : fixed sigma (2 * f)) :
    upper sigma f hf D hq A heven R (SemidirectProduct.inl g) = R.character (.inr false) g := by
  rw [upper_value, A.normal_value, evenCharacter_inner]

theorem upper_galois_fixed (hB : BrauerRealisationInput (Ambient phi))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ))
    (hdelta : delta (G2FixedSixCharacterR26.zeta3 : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ)) :
    Irr.galoisConjugate hB tau (upper sigma f hf D hq A heven R) =
      (upper sigma f hf D hq A heven R).twist
        ((1 : (Ambient phi) ⧸ normal phi →* ℂˣ).comp (QuotientGroup.mk' (normal phi))) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply, Irr.twist_apply]
  calc
    (tau ((upper sigma f hf D hq A heven R).closureValue g) : ℂ) =
        delta (upper sigma f hf D hq A heven R g) := by
      rw [← hagree, Irr.closureValue_coe]
    _ = upper sigma f hf D hq A heven R g := by
      rw [upper_value, evenCharacter_coefficient_fixed sigma f hr D hq A heven R delta hdelta]
    _ = _ := by simp

include A heven in
theorem exists_original_even_matched
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      (R.character (.inr false)).realization ⊤) := by
  obtain ⟨Y, hY, hY1, hreturns⟩ :=
    G2OriginalEvenUpperLowerReturnR28.exists_same_even_return sigma recognition f hf
      A.order heven hq D.hecke (G2OriginalPrincipalInterfacesR28.normal sigma f hr D)
      (normal_hecke sigma f hr D) (exceptionalUnit sigma f hr D)
      (exceptional_hecke sigma f hr D) (exceptional_normal sigma f hr D)
      (exceptional_period sigma f hr D)
  let Z := upper sigma f hf D hq A heven R
  let R0 := (hBA.realise Z.realization).representation
  let T0 := (hBH.realise (linearIrr Y).realization).representation
  let theta := (R.character (.inr false)).realization.pullbackOfEquiv (normalEquiv phi).symm
  let alpha := trivialAlpha sigma recognition f hf A
  let geo := trivial_geometry sigma recognition f hf A hcard
  have hR : ∀ n : normal phi, (R0.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    obtain ⟨g, rfl⟩ := (normalEquiv phi).surjective n
    calc
      (R0.character (normalEquiv phi g : Ambient phi) : ℂ) =
          Z.realization.character (normalEquiv phi g : Ambient phi) :=
        (hBA.realise Z.realization).affords _
      _ = Z (SemidirectProduct.inl g) := congrFun Z.realization_character _
      _ = R.character (.inr false) g := upper_normal sigma f hf D hq A heven R g
      _ = theta.character (normalEquiv phi g) := by
        change R.character (.inr false) g =
          (R.character (.inr false)).realization.character ((normalEquiv phi).symm (normalEquiv phi g))
        rw [MulEquiv.symm_apply_apply, Irr.realization_character]
  have hT : ∀ m : (normal phi ⊓ H : Subgroup (Ambient phi)),
      (T0.character ⟨(m : Ambient phi), m.property.2⟩ : ℂ) = alpha.character m := by
    intro m
    exact ((hBH.realise (linearIrr Y).realization).affords _).trans
      ((congrFun (linearIrr Y).realization_character _).trans
        ((linearIrr_value Y _).trans
          (trivial_lower_trace sigma recognition f hf A Y hY m)))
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
          simpa only [alpha, trivialAlpha_field, FixesFieldInCyclotomicClosure] using hfix
        obtain ⟨delta, hagree, hline, _⟩ := hreturns tau hfixK
        have hz := G2OriginalEvenUpperLowerReturnR28.extension_fixes_same_zeta
          sigma recognition f hf tau hfixK delta hagree
        let ell : (Ambient phi) ⧸ normal phi →* ℂˣ := 1
        obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          (normal phi) H Z (linearIrr Y) hBA hBH tau ell
          (upper_galois_fixed sigma f hf D hq A heven R hBA tau delta hagree hz)
          (linear_galois_twist Y
            (ell.comp ((QuotientGroup.mk' (normal phi)).comp (H).subtype)) hBH tau
            (by
              apply MonoidHom.ext
              intro x
              have hx := congrArg (fun Z : H →* ℂˣ => Z x) hline
              simpa only [ell, MonoidHom.mul_apply, MonoidHom.comp_apply,
                MonoidHom.one_apply, one_mul] using hx))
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

end Feit.G2OriginalEvenMatchedPairR28
