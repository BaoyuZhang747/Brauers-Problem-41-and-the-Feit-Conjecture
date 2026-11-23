import Feit.F4OriginalFixedEightR30
import Feit.F4OriginalLowerGeometryR30
import Feit.CyclicSquareLowerLineR30
import Feit.F4FixedUpperMatchedR30
import Feit.F4OriginalCharacterInertiaR30

/-! Match the prescribed original F4 upper extension to the actual fixed C8
lower line. The nonstable branch restricts that same line to the square
ambient and transports its normal character through the literal intersection
equivalence. No desired matching relation is supplied as background. -/
noncomputable section
namespace Feit.F4OriginalLowerMatchedR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4OriginalPrincipalInterfacesR29

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (hEight : FixedEightInput sigma)
  (chi : Irr (fixed sigma (2 * f)))

local notation "phi" => automorphism sigma (2 * f) hr

include A hEight in
theorem stable_matched
    (R : Representation ℂ (Ambient phi) (Fin chi.realization.degree → ℂ))
    (hirr : Representation.IsIrreducible R)
    (hRnormal : ∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g)
    (hRfixed : ∀ (s : ℂ ≃+* ℂ), (∀ z : ℂ, z ∈ cyclotomicField 8 → s z = z) →
      ∀ a, s (R.character a) = R.character a)
    (hinv : ∀ g, chi (phi g) = chi g)
    (hBA : BrauerRealisationInput (Ambient phi))
    (hBH : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨z, hz⟩ := hEight
  let L0 := F4OriginalFixedEightR30.lower sigma z
  letI := F4OriginalFixedEightR30.lowerFinite sigma z hz
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
  have hcard : Nat.card L0 = 8 := F4OriginalFixedEightR30.lower_card sigma z hz
  let M := F4FixedCyclicLowerR29.lower sigma (2 * f) hr L0 hL0
  let h := F4FixedCyclicLowerR29.element sigma (2 * f) hr L0 hL0
  let H := CyclicNormCarrier.carrier M h
  obtain ⟨beta0, hb, _, Y, hY, _, hYfixed⟩ :=
    F4OriginalFixedEightR30.same_original_line sigma z (2 * f) hr A.order hz
  let alpha := F4OriginalLowerGeometryR30.alpha sigma f hr A L0 hL0 beta0
  exact F4FixedUpperMatchedR30.exists_realization phi chi R hirr H alpha Y
    (F4OriginalLowerGeometryR30.geometry sigma f hr A L0 hL0 hcard)
    (G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A) hBA (hBH H)
    hRnormal hRfixed (F4OriginalLowerGeometryR30.lower_trace sigma f hr A L0 hL0 beta0 Y hY)
    (F4OriginalLowerGeometryR30.alpha_field sigma f hr A L0 hL0 hcard beta0 hb)
    hYfixed (characterStabilizer chi)
    (F4OriginalCharacterInertiaR30.stable_action_image sigma f hr A chi hinv)

variable (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (HD : HeckeData sigma f hr D n)

include A hEight HD in
theorem nonstable_matched
    (hchi : Principal sigma f hr D chi)
    (hnot : ¬ ∀ g, chi (phi g) = chi g)
    (R : Representation ℂ (Ambient (phi ^ 2)) (Fin chi.realization.degree → ℂ))
    (hirr : Representation.IsIrreducible R)
    (hRnormal : ∀ g, R (SemidirectProduct.inl g) = chi.realization.representation g)
    (hRfixed : ∀ (s : ℂ ≃+* ℂ) a, s (R.character a) = R.character a)
    (hBA : BrauerRealisationInput (Ambient (phi ^ 2)))
    (hBH : ∀ H : Subgroup (Ambient (phi ^ 2)), BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨z, hz⟩ := hEight
  let L0 := F4OriginalFixedEightR30.lower sigma z
  letI := F4OriginalFixedEightR30.lowerFinite sigma z hz
  let hL0 := F4OriginalFixedEightR30.lower_fixed sigma z
  have hcard : Nat.card L0 = 8 := F4OriginalFixedEightR30.lower_card sigma z hz
  let M := F4FixedCyclicLowerR29.lower sigma (2 * f) hr L0 hL0
  let h := F4FixedCyclicLowerR29.element sigma (2 * f) hr L0 hL0
  let H := CyclicNormCarrier.carrier M h
  obtain ⟨beta0, hb, _, Y, hY, _, hYfixed⟩ :=
    F4OriginalFixedEightR30.same_original_line sigma z (2 * f) hr A.order hz
  let alpha := F4OriginalLowerGeometryR30.alpha sigma f hr A L0 hL0 beta0
  let H2 := CyclicSquareLowerLineR30.lower phi H
  let e := CyclicSquareLowerLineR30.intersectionEquiv phi H
  let alpha2 := alpha.pullback e.toMonoidHom e.surjective
  let Y2 := CyclicSquareLowerLineR30.line phi H Y
  have ha : alpha2.field = cyclotomicField 8 :=
    (alpha.pullback_field e.toMonoidHom e.surjective).trans
      (F4OriginalLowerGeometryR30.alpha_field sigma f hr A L0 hL0 hcard beta0 hb)
  have hYn (m : (normal (phi ^ 2) ⊓ H2 : Subgroup (Ambient (phi ^ 2)))) :
      (Y2 ⟨m.val, m.property.2⟩ : ℂ) = alpha2.character m := by
    have hleft := congrArg (fun z : ℂˣ => (z : ℂ))
      (CyclicSquareLowerLineR30.line_normal_value phi H Y m)
    exact hleft.trans
      ((F4OriginalLowerGeometryR30.lower_trace sigma f hr A L0 hL0 beta0 Y hY (e m)).trans
        (alpha.pullback_character e.toMonoidHom e.surjective m).symm)
  have hY2 : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 8) tau →
        LinearCharacterGalois.coefficient tau Y2 = Y2 := by
    intro tau hfix
    exact CyclicSquareLowerLineR30.line_coefficient_fixed phi H Y tau (hYfixed tau hfix)
  exact F4FixedUpperMatchedR30.exists_realization (phi ^ 2) chi R hirr H2 alpha2 Y2
    (CyclicSquareLowerLineR30.geometry phi H
      (F4OriginalLowerGeometryR30.geometry sigma f hr A L0 hL0 hcard))
    (G2OriginalFieldAmbientR28.centralizer_eq_bot sigma f hr A) hBA (hBH H2)
    hRnormal (fun s _ a => hRfixed s a) hYn ha hY2 (characterStabilizer chi)
    (F4OriginalCharacterInertiaR30.nonstable_action_image sigma f hr A D n HD chi hchi hnot)

end Feit.F4OriginalLowerMatchedR30
