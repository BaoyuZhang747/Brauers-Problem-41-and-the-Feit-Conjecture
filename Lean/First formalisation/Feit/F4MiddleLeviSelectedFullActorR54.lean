import Feit.F4MiddleLeviOriginalConclusionR31

/-! Select the characters actually constructed by the retained middle-Levi
raw theorem, then extract only its two exchanged scalar-label realizations.
No character census, field result, extension or matched pair is an input.
Actual target trace identification and exhaustive population remain internal. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.F4MiddleLeviSelectedFullActorR54
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 CarterConnectedCentreFixedPairR28
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (Aut : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr
local notation "Q0" => ((2 : ℚ) ^ f) ^ 3

variable {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma (2 * f))} (C : RootCoordinates P base D)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2)
  (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2)
  (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = (automorphism sigma (2 * f) hr) ^ 2)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (rhoQ : Representation ℚ (C.levi J) (Fin d → ℚ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic base J))
  (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic base J))
  (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)

set_option Elab.async false

/-- The literal character family derived from the same raw data. -/
def selectedCharacters
    (hP : (C.parabolic base J).map (gamma).toMonoidHom = C.parabolic base J)
    (hL : (C.levi J).map (gamma).toMonoidHom = C.levi J)
    (hU : ∀ x ∈ C.radical base J, gamma x ∈ C.radical base J)
    (hinv : ∀ l : C.levi J,
      rho.character (subgroupEquiv gamma (C.levi J) (C.levi J) hL l) = rho.character l)
    (hsplit : B2RationalSplitModelInputR30.Input Q0)
    (w : Fin 2 → D.W)
    (hpair : ∀ i, pairStabilizes C J rho (w i)) (hwne : ∀ i, w i ≠ 1)
    (hcoset : ∀ i, ∃ p0 q0 : C.parabolic base J,
      gamma (C.representative (w i)) =
        (p0 : S) * C.representative (w (Fin.revPerm i)) * (q0 : S))
    (A : Fin 2 → IntertwiningMap R R)
    (hsupport : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic base J) Z (C.representative (w i)))
    (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
      ((Q0 : ℂ) - 1) • (A i).toLinearMap + (Q0 : ℂ) • 1)
    (Phi : ℂ ⊗[ℚ] B2RationalSplitModelInputR30.Hecke Q0 ≃ₐ[ℂ] IntertwiningMap R R)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => Q0) i) = A i) :
    B2RationalSplitModelInputR30.Label → Irr S :=
  Classical.choose (F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
      (sigma := sigma) (f := f) (hr := hr) (Aut := Aut)
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
      (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F)
      (hF := hF) (J := J) (hJ := hJ) (rho := rho)
      (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e)
      (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL)
      (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w)
      (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A)
      (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi))

/-- Only the two exchanged scalar labels are selected. -/
theorem selected_relation
    (hP : (C.parabolic base J).map (gamma).toMonoidHom = C.parabolic base J)
    (hL : (C.levi J).map (gamma).toMonoidHom = C.levi J)
    (hU : ∀ x ∈ C.radical base J, gamma x ∈ C.radical base J)
    (hinv : ∀ l : C.levi J,
      rho.character (subgroupEquiv gamma (C.levi J) (C.levi J) hL l) = rho.character l)
    (hsplit : B2RationalSplitModelInputR30.Input Q0)
    (w : Fin 2 → D.W)
    (hpair : ∀ i, pairStabilizes C J rho (w i)) (hwne : ∀ i, w i ≠ 1)
    (hcoset : ∀ i, ∃ p0 q0 : C.parabolic base J,
      gamma (C.representative (w i)) =
        (p0 : S) * C.representative (w (Fin.revPerm i)) * (q0 : S))
    (A : Fin 2 → IntertwiningMap R R)
    (hsupport : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic base J) Z (C.representative (w i)))
    (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
      ((Q0 : ℂ) - 1) • (A i).toLinearMap + (Q0 : ℂ) • 1)
    (Phi : ℂ ⊗[ℚ] B2RationalSplitModelInputR30.Hecke Q0 ≃ₐ[ℂ] IntertwiningMap R R)
    (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => Q0) i) = A i)
    (a b : Bool) (hab : a ≠ b) :
    let chi := (selectedCharacters
      (sigma := sigma) (f := f) (hr := hr) (Aut := Aut)
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
      (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F)
      (hF := hF) (J := J) (hJ := hJ) (rho := rho)
      (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e)
      (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL)
      (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w)
      (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A)
      (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi)) (.inl (a, b))
    Nonempty (CyclotomicMatchedPairRealization S chi.realization
      chi.realization.automorphismStabilizer) := by
  let chi := (selectedCharacters
      (sigma := sigma) (f := f) (hr := hr) (Aut := Aut)
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
      (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F)
      (hF := hF) (J := J) (hJ := hJ) (rho := rho)
      (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e)
      (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL)
      (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w)
      (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A)
      (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi)) (.inl (a, b))
  change Nonempty (CyclotomicMatchedPairRealization S chi.realization
    chi.realization.automorphismStabilizer)
  have hactor : characterStabilizer chi = chi.realization.automorphismStabilizer := by
    ext u
    change (∀ x, chi (u x) = chi x) ↔
      (∀ x, chi.realization.character (u x) = chi.realization.character x)
    rw [Irr.realization_character]
  rw [← hactor]
  exact ((Classical.choose_spec (F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
      (sigma := sigma) (f := f) (hr := hr) (Aut := Aut)
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
      (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F)
      (hF := hF) (J := J) (hJ := hJ) (rho := rho)
      (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e)
      (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL)
      (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w)
      (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A)
      (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi))).2.2.2.2 a b hab).2

end Feit.F4MiddleLeviSelectedFullActorR54
