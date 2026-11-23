import Feit.AxiomGate
import Feit.G2OriginalSourceConditionR54
import Feit.F4OriginalPrincipalConclusionR30
import Feit.F4MiddleLeviSelectedFullActorR54
import Feit.F4OriginalCoxeterFullActorR54
import Feit.F4RationalCuspidalFullActorR54
import Feit.F4RationalCuspidalRawContextR54
import Feit.F4IsolatedFullActorR54
import Feit.F4CharacteristicTwoIsolatedFullActorR54

/-! Typed original F4 raw-case union. Each route stores only the actual
retained raw telescope and the target character identification. The pair is
derived in that route before the union uses it. No family source conclusion,
extension, matched pair or arbitrary finish is a constructor field.

All-character population and actual cover identification remain INTERNAL.
Faithful 2.F4(2) is not included by inference from the ordinary model name.
Type0 original carriers are selected throughout this finite-model interface. -/
noncomputable section
set_option Elab.async false
open scoped Classical TensorProduct BigOperators
namespace Feit.F4OriginalSourceConditionR54
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient

def onTrace {M Target : Type} [Group M] [Group Target]
    (psi : Irr M) (target : Irr Target) (e : M ≃* Target)
    (ht : ∀ m, psi m = target (e m))
    (P : CyclotomicMatchedPairRealization M psi.realization
      psi.realization.automorphismStabilizer) :
    CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer := by
  have htrace : ∀ m, psi.realization.character m = target.realization.character (e m) := by
    simpa only [Irr.realization_character] using ht
  exact TypeASourceTransportR43.onEquiv P target.realization e htrace _
    (TypeASourceTransportR43.stabilizer_map_of_trace target.realization e htrace)

def onTraceCharacter {M Target : Type} [Group M] [Group Target]
    (psi : Irr M) (target : Irr Target) (e : M ≃* Target)
    (ht : ∀ m, psi m = target (e m))
    (P : CyclotomicMatchedPairRealization M psi.realization (characterStabilizer psi)) :
    CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer :=
  G2OriginalSourceConditionR54.onTrace psi target e ht P

namespace OrdinaryToral
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {F0 L : Type} [Field F0] [Fintype F0] [Field L] [Algebra F0 L] [IsAlgClosed L]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {f : ℕ} {hf : 0 < f} [Fintype (fixed (pointEnd L sigma) f)]
      {p : ℕ} {psi : Irr (fixed (pointEnd L sigma) f)}
      (D : OrdinaryFieldOriginalInputsR54.Toral F0 L G sigma f hf p psi)
      (modelEquiv : fixed (pointEnd L sigma) f ≃* Target)
      (targetTrace : ∀ x, (psi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk D modelEquiv targetTrace =>
      obtain ⟨P, _⟩ := OrdinaryFieldOriginalInputsR54.toral_relation _ _ _ _ _ _ _ _ D
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end OrdinaryToral

namespace OrdinaryNontoral
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {F0 L : Type} [Field F0] [Fintype F0] [Field L] [Algebra F0 L] [IsAlgClosed L]
      {G : Grp (Over (Spec (CommRingCat.of L)))} {sigma : End G}
      {f : ℕ} {hf : 0 < f} [Fintype (fixed (pointEnd L sigma) f)]
      {p : ℕ} {psi : Irr (fixed (pointEnd L sigma) f)}
      (C : OrdinaryFieldOriginalInputsR54.Common F0 L G sigma f hf p psi)
      (D : OrdinaryFieldOriginalInputsR54.Nontoral F0 L G sigma f hf p psi C)
      (uniformData : OrdinaryFieldOriginalInputsR54.UniformDataType F0 L G sigma f hf p psi C
      D.quotient D.quotientAction D.quotientCharacter D.quotientInput D.fullScalar D.q0)
      (uniformCompare : OrdinaryFieldOriginalInputsR54.UniformComparisonType F0 L G sigma f hf p psi C)
      (modelEquiv : fixed (pointEnd L sigma) f ≃* Target)
      (targetTrace : ∀ x, (psi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk C D uniformData uniformCompare modelEquiv targetTrace =>
      obtain ⟨P, _⟩ := OrdinaryFieldOriginalInputsR54.nontoral_relation _ _ _ _ _ _ _ _ C D uniformData uniformCompare
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end OrdinaryNontoral

namespace ProperLevi
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {K k : Type} [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
      {p : ℕ} [CharP k p]
      {H G : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} [Mono i.hom.hom]
      {FH : End H} {F : End G} [Fintype (fixedPoints k F)]
      {phi : MulAut (fixedPoints k F)} {psi : Irr (fixedPoints k F)}
      {I : Type} [MulAction (Subgroup.zpowers phi) I]
      {label : Irr (fixedPoints k F) → I}
      (D : OriginalProperLeviInputsR43.Input K k (p := p) H G i FH F phi psi label)
      (hp : p.Prime) (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
      (hBrauer : ∀ (X : Type) [Group X] [Finite X], BrauerRealisationInput X)
      (modelEquiv : fixedPoints k F ≃* Target)
      (targetTrace : ∀ x, (psi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk D hp hLang hBrauer modelEquiv targetTrace =>
      obtain ⟨P⟩ := OriginalProperLeviInputsR43.original_relation _ _ _ _ _ _ _ _ _ _ hp hLang hBrauer D
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end ProperLevi

namespace Principal
open Representation EndomorphismFixedPeriodR11 F4OriginalPrincipalInterfacesR29
open CyclicAutomorphismAmbient

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
      [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
      {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → Type)
      [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
      (H : HeckeData sigma f hr D n)
      (QFull : Hecke f ≃ₐ[ℚ] IntertwiningMap (normal sigma f hr D) (normal sigma f hr D))
      (hQFull : ∀ a, (QFull a).toLinearMap = D.hecke a)
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
      (hEight : FixedEightInput sigma)
      (B : Type) [Ring B] [Algebra quadraticField B]
      {κ : Type} [Fintype κ] [DecidableEq κ]
      (d : κ → Type) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
      [∀ a, Nonempty (d a)]
      (hBA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) hr)))
      (hBH : ∀ L : Subgroup (Ambient (automorphism sigma (2 * f) hr)), BrauerRealisationInput L)
      (hBA2 : BrauerRealisationInput (Ambient ((automorphism sigma (2 * f) hr) ^ 2)))
      (hBH2 : ∀ L : Subgroup (Ambient ((automorphism sigma (2 * f) hr) ^ 2)), BrauerRealisationInput L)
      (hwhole : F4WholeCrossedHeckeInputR30.Input sigma f hr D n H B d)
      (chi : Irr (fixed sigma (2 * f))) (hchi : Principal sigma f hr D chi)
      (modelEquiv : fixed sigma (2 * f) ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk sigma f hr D n H QFull hQFull A hEight B d hBA hBH hBA2 hBH2 hwhole chi hchi modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4OriginalPrincipalConclusionR30.exists_original_principal_matched
        (sigma := sigma) (f := f) (hr := hr) (D := D) (n := n) (H := H) (QFull := QFull) (hQFull := hQFull) (A := A) (hEight := hEight) (B := B) (d := d) (hBA := hBA) (hBH := hBH) (hBA2 := hBA2) (hBH2 := hBH2) (hwhole := hwhole) (chi := chi) (hchi := hchi)
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end Principal

namespace MiddleExchanged
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 CarterConnectedCentreFixedPairR28
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
      [Fintype (fixed sigma (2 * f))]
      (Aut : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
      {I V W : Type} [Fintype I]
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
      {k : Type} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
      (F : FieldAction C pin) (hF : F.phi = (automorphism sigma (2 * f) hr) ^ 2)
      (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
      (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
      (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
      (rhoQ : Representation ℚ (C.levi J) (Fin d → ℚ))
      (e : Representation.Equiv (coordinateScalarExtension (algebraMap ℚ ℂ) rhoQ) rho)
      (hAmbient : BrauerRealisationInput (Ambient F.phi))
      (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))
      (hP : (C.parabolic base J).map ((automorphism sigma (2 * f) hr)).toMonoidHom = C.parabolic base J)
      (hL : (C.levi J).map ((automorphism sigma (2 * f) hr)).toMonoidHom = C.levi J)
      (hU : ∀ x ∈ C.radical base J, (automorphism sigma (2 * f) hr) x ∈ C.radical base J)
      (hinv : ∀ l : C.levi J,
      rho.character (subgroupEquiv (automorphism sigma (2 * f) hr) (C.levi J) (C.levi J) hL l) = rho.character l)
      (hsplit : B2RationalSplitModelInputR30.Input (((2 : ℚ) ^ f) ^ 3))
      (w : Fin 2 → D.W)
      (hpair : ∀ i, pairStabilizes C J rho (w i)) (hwne : ∀ i, w i ≠ 1)
      (hcoset : ∀ i, ∃ p0 q0 : C.parabolic base J,
      (automorphism sigma (2 * f) hr) (C.representative (w i)) =
      (p0 : (fixed sigma (2 * f))) * C.representative (w (Fin.revPerm i)) * (q0 : (fixed sigma (2 * f))))
      (A : Fin 2 → IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic base J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)) (Representation.coind (Subgroup.subtype (C.parabolic base J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)))
      (hsupport : ∀ i, A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic base J) (standardInflated C ((standardGeometry C (original_geometry C hstruct hroot hlevi))) J hJ rho) (C.representative (w i)))
      (hquad : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
      (((((2 : ℚ) ^ f) ^ 3) : ℂ) - 1) • (A i).toLinearMap + ((((2 : ℚ) ^ f) ^ 3) : ℂ) • 1)
      (Phi : ℂ ⊗[ℚ] B2RationalSplitModelInputR30.Hecke (((2 : ℚ) ^ f) ^ 3) ≃ₐ[ℂ] IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic base J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)) (Representation.coind (Subgroup.subtype (C.parabolic base J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho)))
      (hPhi : ∀ i, Phi (1 ⊗ₜ[ℚ] CoxeterHeckePresentationR2.generator ℚ
      (CoxeterMatrix.B 2) (fun _ => (((2 : ℚ) ^ f) ^ 3)) i) = A i)
      (a b : Bool) (hab : a ≠ b)
      (modelEquiv : fixed sigma (2 * f) ≃* Target)
      (targetTrace : ∀ x, (F4MiddleLeviSelectedFullActorR54.selectedCharacters (sigma := sigma) (f := f) (hr := hr) (Aut := Aut) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (hF := hF) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e) (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL) (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w) (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A) (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi) (.inl (a, b))) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk sigma f hr Aut C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 F hF J hJ rho hirr hcusp rhoQ e hAmbient hHP hP hL hU hinv hsplit w hpair hwne hcoset A hsupport hquad Phi hPhi a b hab modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4MiddleLeviSelectedFullActorR54.selected_relation
        (sigma := sigma) (f := f) (hr := hr) (Aut := Aut) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (hF := hF) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (rhoQ := rhoQ) (e := e) (hAmbient := hAmbient) (hHP := hHP) (hP := hP) (hL := hL) (hU := hU) (hinv := hinv) (hsplit := hsplit) (w := w) (hpair := hpair) (hwne := hwne) (hcoset := hcoset) (A := A) (hsupport := hsupport) (hquad := hquad) (Phi := Phi) (hPhi := hPhi) (a := a) (b := b) (hab := hab)
      exact ⟨onTrace _ target modelEquiv targetTrace P⟩

end MiddleExchanged

namespace CoxeterNonreal
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4OriginalCoxeterUpperR30 F4OriginalCoxeterLowerR30
open F4CoxeterCyclicLowerR30 F4CoxeterCoefficientRowsR30
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
      (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
      (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
      (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
      (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
      {Borels : Type} (D : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) f hr)
      (xi : (cyclotomicField 12)ˣ) (hxi : NonrealPhase xi)
      (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 12)
      (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
      (hchi : chi.field ≤ cyclotomicField 12)
      (U : UniformCohomologyInput.{0} D (cyclotomicField 12)
      (cyclotomicField_le_closure (by decide)) twelfth_I_mem xi twelfthFactor chi)
      (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H)
      (modelEquiv : fixed (pointEnd L sigma) (2 * f) ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk F L G sigma hLang hDomain f hr A D xi hxi z hz chi hchi U hBA hBN hBQ hBH modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4OriginalCoxeterFullActorR54.nonreal_relation
        (F := F) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain) (f := f) (hr := hr) (A := A) (D := D) (xi := xi) (hxi := hxi) (z := z) (hz := hz) (chi := chi) (hchi := hchi) (U := U) (hBA := hBA) (hBN := hBN) (hBQ := hBQ) (hBH := hBH)
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end CoxeterNonreal

namespace CoxeterB2
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4OriginalCoxeterUpperR30 F4OriginalCoxeterLowerR30
open F4CoxeterCyclicLowerR30 F4CoxeterCoefficientRowsR30
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
      (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
      (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
      (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
      (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
      {Borels : Type} (D : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) f hr)
      (j : Fin 3)
      (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 8)
      (chi : Irr (fixed (pointEnd L sigma) (2 * f))) (hchi : chi.field = ⊥)
      (U : UniformCohomologyInput.{0} D (cyclotomicField 8)
      (cyclotomicField_le_closure (by decide)) eighth_I_mem (-1)
      (eighthRoot ^ (j.val + 1)) chi)
      (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
      (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H)
      (modelEquiv : fixed (pointEnd L sigma) (2 * f) ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk F L G sigma hLang hDomain f hr A D j z hz chi hchi U hBA hBN hBQ hBH modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4OriginalCoxeterFullActorR54.b2_relation
        (F := F) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain) (f := f) (hr := hr) (A := A) (D := D) (j := j) (z := z) (hz := hz) (chi := chi) (hchi := hchi) (U := U) (hBA := hBA) (hBN := hBN) (hBQ := hBQ) (hBH := hBH)
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end CoxeterB2

namespace RationalCuspidal
open NumberField IsDedekindDomain EndomorphismFixedPeriodR11
open CyclicAutomorphismAmbient CoxeterGalleryRegularGlobalR30
open G2PlusEvenFixedSubgroupR30 F4CoxeterCoefficientRowsR30
open F4FullWeightFamilySelectionR32 F4HeckeFourierPolynomialSumsR32
open F4RationalCuspidalRawConclusionR32
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
attribute [local instance] F4RationalCuspidalRawConclusionR32.Internal.completionCharZero F4RationalCuspidalRawConclusionR32.Internal.closureCharZero

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
      (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma0 : End G)
      (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
      (hDomain : FiniteModelSteinbergR11.Domain F L G sigma0)
      (f : ℕ) (hr : 0 < 2 * f)
      [Fintype (fixed (pointEnd L sigma0) (2 * f))]
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma0) f hr)
      (z : fixed (pointEnd L sigma0) 1) (hz : orderOf z = 8)
      (chi : Irr (fixed (pointEnd L sigma0) (2 * f))) (hchi : chi.field = ⊥)
      (hinv : ∀ g : fixed (pointEnd L sigma0) (2 * f),
      chi (automorphism (pointEnd L sigma0) (2 * f) hr g) = chi g)
      (row : Fin 3)
      (models : F4RationalCuspidalGlobalR31.Models
      (sigma := pointEnd L sigma0) (hr := hr)
      (F4RationalCuspidalRawConclusionR32.root f hr (decide (row = 0))))
      {B : Type}
      (rawContext : F4RationalCuspidalRawContextR54.RawContext
        F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models (B := B))
      (modelEquiv : fixed (pointEnd L sigma0) (2 * f) ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models rawContext modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4RationalCuspidalRawContextR54.from_rawContext
        F L G sigma0 hLang hDomain f hr A z hz chi hchi hinv row models rawContext
      exact ⟨onTraceCharacter _ target modelEquiv targetTrace P⟩

end RationalCuspidal

namespace OddIsolated
open CyclicAutomorphismAmbient LangFixedTransporterR3
open F4IsolatedOriginalSourceBindingR44

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {G Ddual : Type} [Group G] [Fintype G] [Nontrivial G] [Group Ddual]
      (phi : MulAut G) (p f : ℕ) (psi : MulAut Ddual)
      (hq : 2 ≤ p ^ f)
      (A : G2OriginalIsolatedOddR29.FieldRecognition phi f)
      (isolated : fixedSubgroup (psi ^ f) → Prop)
      (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
      (series : fixedSubgroup (psi ^ f) → Set (Irr G))
      (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
      (C : ParameterClassification p (fixedSubgroup (psi ^ f)) isolated centralizerClass)
      (B : OriginalSources phi p f psi isolated centralizerClass series)
      (t : fixedSubgroup (psi ^ f)) (ht : isolated t) (hne : t ≠ 1)
      (chi : Irr G) (hchi : chi ∈ series t)
      (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
      (modelEquiv : G ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk phi p f psi hq A isolated centralizerClass series hseries C B t ht hne chi hchi hBrauer modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4IsolatedFullActorR54.original_isolated_full_stabilizer
        (phi := phi) (p := p) (f := f) (psi := psi) (hq := hq) (A := A) (isolated := isolated) (centralizerClass := centralizerClass) (series := series) (hseries := hseries) (C := C) (B := B) (t := t) (ht := ht) (hne := hne) (chi := chi) (hchi := hchi) (hBrauer := hBrauer)
      exact ⟨onTrace _ target modelEquiv targetTrace P⟩

end OddIsolated

namespace Char2Equal
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8 IsotypicStabilizerTraceR2
open CharacterExtensions F4EqualOriginalPeriodR34
open LangFixedTransporterR3 G2IsolatedRationalInversionR30
attribute [local instance] F4EqualOriginalConclusionR35.torusFintype

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
      [Fintype (fixed sigma (2 * f))]
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))
      {D : Type} [Group D] (q : ℕ) (hq : 2 ≤ q) (F : MulAut D)
      (s : fixedSubgroup F) (hs : orderOf s = 3) (phi : MulAut (fixed sigma (2 * f)))
      (degree : Fin 3 → ℕ)
      (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
      (J : F4IsolatedJordanAdapterR34.JordanSource s phi 3
      (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)))
      (w : D) (hw : w * (s : D) * w⁻¹ = (s : D)⁻¹)
      (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
      (hswap : ∀ a b : Fin 3, ∀ g : (fixed sigma (2 * f)),
      J.character s (b, a) ((automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) g) = J.character s (a, b) g)
      (label : Fin 3)
      {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
      (C : PublishedCompactSupport k 2) (Y Yvarying : Geometry k)
      (ell : CoefficientPrime 2) {H : Type} [Group H] [Finite H]
      (action : H →* CategoryTheory.Aut Y.obj)
      (T : Subgroup H) (eta : Irr T)
      (hetaDegree : eta.degree = 1) (hetaField : eta.field ≤ (cyclotomicField 3))
      (j : (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f))) →* stabilizer T eta)
      (varyingAction : ((Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))) × T) →* CategoryTheory.Aut Yvarying.obj)
      (R : VirtualCharacter (Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))))
      (hBorel : ∀ n : (Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))),
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C Y ell action (inclusion T eta (j (n : (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f))))) * t⁻¹) =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
      eulerTrace C Yvarying ell varyingAction (n, t⁻¹))
      (hTaylor : ∀ n : (Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))),
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
      eulerTrace C Yvarying ell varyingAction (n, t) = VirtualCharacter.character R n)
      (hInt : IntegerTraceInput C)
      {W : Type} [Group W] (e : W ≃* Equiv.Perm (Fin 3))
      (weyl : W) (hweyl : orderOf weyl = 3) (c d : Fin 3 → ℤ)
      (hc : ∑ i, (c i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({weyl ^ cofactor f} : Set W)) : ℤ))
      (hd : ∑ i, (d i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({(weyl⁻¹) ^ cofactor f} : Set W)) : ℤ))
      (ec ed epsilon : ℤ) (hec : ec ^ 2 = 1) (hed : ed ^ 2 = 1)
      (hepsilon : epsilon ^ 2 = 1)
      (hc0 : c 0 = 1) (hc2 : c 2 = ec) (hd0 : d 0 = 1) (hd2 : d 2 = ed)
      (hcomparison : ∀ a b : Fin 3,
      R (CharacterExtensions.normalCharacter (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (CyclicAutomorphismAmbient.normalCharacter (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) (J.character s (a, b))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f))) (le_quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))) = epsilon * (c a * d b))
      (z12 : fixed sigma 1) (hz12 : orderOf z12 = 12)
      (hBA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))))
      (hBH : ∀ U : Subgroup (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))), BrauerRealisationInput U)
      (hBN0 : BrauerRealisationInput (Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f)))))
      (hBQ0 : BrauerRealisationInput ((quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f))) ⧸ (Subgroup.subgroupOf (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (quotientPreimage (normal (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf))) (Subgroup.zpowers (generator (automorphism sigma (2 * f) (Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf)) ^ threePart f))))))
      (modelEquiv : fixed sigma (2 * f) ≃* Target)
      (targetTrace : ∀ x, (J.character s (label, label)) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk sigma f hf A q hq F s hs phi degree hshape J w hw hLang hswap label C Y Yvarying ell action T eta hetaDegree hetaField j varyingAction R hBorel hTaylor hInt e weyl hweyl c d hc hd ec ed epsilon hec hed hepsilon hc0 hc2 hd0 hd2 hcomparison z12 hz12 hBA hBH hBN0 hBQ0 modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4CharacteristicTwoIsolatedFullActorR54.Equal.relation
        (sigma := sigma) (f := f) (hf := hf) (A := A) (q := q) (hq := hq) (F := F) (s := s) (hs := hs) (phi := phi) (degree := degree) (hshape := hshape) (J := J) (w := w) (hw := hw) (hLang := hLang) (hswap := hswap) (label := label) (C := C) (Y := Y) (Yvarying := Yvarying) (ell := ell) (action := action) (T := T) (eta := eta) (hetaDegree := hetaDegree) (hetaField := hetaField) (j := j) (varyingAction := varyingAction) (R := R) (hBorel := hBorel) (hTaylor := hTaylor) (hInt := hInt) (e := e) (weyl := weyl) (hweyl := hweyl) (c := c) (d := d) (hc := hc) (hd := hd) (ec := ec) (ed := ed) (epsilon := epsilon) (hec := hec) (hed := hed) (hepsilon := hepsilon) (hc0 := hc0) (hc2 := hc2) (hd0 := hd0) (hd2 := hd2) (hcomparison := hcomparison) (z12 := z12) (hz12 := hz12) (hBA := hBA) (hBH := hBH) (hBN0 := hBN0) (hBQ0 := hBQ0)
      exact ⟨onTrace _ target modelEquiv targetTrace P⟩

end Char2Equal

namespace Char2Unequal
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient LangFixedTransporterR3
open G2IsolatedRationalInversionR30 G2IsolatedFieldParameterR30
open F4IsolatedOriginalSourceBindingR44

/-- Exact raw data for this original route; the target is identified by trace. -/
inductive Input (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | mk
      {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
      [Fintype (fixed sigma (2 * f))] [Nontrivial (fixed sigma (2 * f))]
      (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
      {D : Type} [Group D] (psi delta : MulAut D)
      (hcomm : ∀ x, (psi ^ f) (delta x) = delta ((psi ^ f) x))
      (t : fixedSubgroup (psi ^ f)) (hq : 2 ≤ 2 ^ f) (degree : Fin 3 → ℕ)
      (hshape : degree = G2SplitJordanRationalityR31.splitDegree (2 ^ f) ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree (2 ^ f))
      (J : F4IsolatedJordanAdapterR34.JordanSource t ((automorphism sigma (2 * f) hr) ^ 2) 3
      (fun j : Fin 3 × Fin 3 => (degree j.1,degree j.2)))
      (geometric : D) (hgeometric : geometric * (t : D) * geometric⁻¹ = delta (t : D))
      (hLang : Function.Surjective (lang (centralizerFrobenius (psi ^ f) t)))
      (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
      (hdegree : ∀ j, (degree (gammaLabel j).1,degree (gammaLabel j).2) =
      (degree j.2,degree j.1))
      (hcovariance : ∀ j x, J.character t j x =
      J.character (fieldParameter (psi ^ f) delta hcomm t) (gammaLabel j) (((automorphism sigma (2 * f) hr)).symm x))
      (isolated : fixedSubgroup (psi ^ f) → Prop)
      (centralizerClass : fixedSubgroup (psi ^ f) → Option IsolatedClass)
      (series : fixedSubgroup (psi ^ f) → Set (Irr (fixed sigma (2 * f))))
      (hseries : ∀ v x, series (v * x * v⁻¹) = series x)
      (jordan : (Fin 3 × Fin 3) ≃ series t)
      (htrace : ∀ j x, (jordan j).val x = J.character t j x)
      (C : ParameterClassification 2 (fixedSubgroup (psi ^ f)) isolated centralizerClass)
      (B : OriginalSources ((automorphism sigma (2 * f) hr) ^ 2) 2 f psi isolated centralizerClass series)
      (ht : isolated t) (hne : t ≠ 1)
      (chi : Irr (fixed sigma (2 * f))) (hchi : chi ∈ series t)
      (hunequal : (jordan.symm ⟨chi,hchi⟩).1 ≠ (jordan.symm ⟨chi,hchi⟩).2)
      (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
      (modelEquiv : fixed sigma (2 * f) ≃* Target)
      (targetTrace : ∀ x, (chi) x = target (modelEquiv x)) : Input Target target

/-- Derive the parent pair before identifying the actual target full actor. -/
theorem relation {Target : Type} [Group Target] (target : Irr Target)
    (D : Input Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | mk sigma f hr A psi delta hcomm t hq degree hshape J geometric hgeometric hLang gammaLabel hdegree hcovariance isolated centralizerClass series hseries jordan htrace C B ht hne chi hchi hunequal hBrauer modelEquiv targetTrace =>
      obtain ⟨P⟩ := F4CharacteristicTwoIsolatedFullActorR54.Unequal.relation
        (sigma := sigma) (f := f) (hr := hr) (A := A) (psi := psi) (delta := delta) (hcomm := hcomm) (t := t) (hq := hq) (degree := degree) (hshape := hshape) (J := J) (geometric := geometric) (hgeometric := hgeometric) (hLang := hLang) (gammaLabel := gammaLabel) (hdegree := hdegree) (hcovariance := hcovariance) (isolated := isolated) (centralizerClass := centralizerClass) (series := series) (hseries := hseries) (jordan := jordan) (htrace := htrace) (C := C) (B := B) (ht := ht) (hne := hne) (chi := chi) (hchi := hchi) (hunequal := hunequal) (hBrauer := hBrauer)
      exact ⟨onTrace _ target modelEquiv targetTrace P⟩

end Char2Unequal

/-- Exactly eleven raw original routes, without a conclusion-valued field. -/
inductive RawCase (Target : Type) [Group Target] (target : Irr Target) : Type 1 where
  | ordinaryToral (D : OrdinaryToral.Input Target target) : RawCase Target target
  | ordinaryNontoral (D : OrdinaryNontoral.Input Target target) : RawCase Target target
  | properLevi (D : ProperLevi.Input Target target) : RawCase Target target
  | principal (D : Principal.Input Target target) : RawCase Target target
  | middleExchanged (D : MiddleExchanged.Input Target target) : RawCase Target target
  | coxeterNonreal (D : CoxeterNonreal.Input Target target) : RawCase Target target
  | coxeterB2 (D : CoxeterB2.Input Target target) : RawCase Target target
  | rationalCuspidal (D : RationalCuspidal.Input Target target) : RawCase Target target
  | oddIsolated (D : OddIsolated.Input Target target) : RawCase Target target
  | char2Equal (D : Char2Equal.Input Target target) : RawCase Target target
  | char2Unequal (D : Char2Unequal.Input Target target) : RawCase Target target

theorem full_stabilizer {Target : Type} [Group Target] (target : Irr Target)
    (D : RawCase Target target) :
    Nonempty (CyclotomicMatchedPairRealization Target target.realization
      target.realization.automorphismStabilizer) := by
  cases D with
  | ordinaryToral D => exact OrdinaryToral.relation target D
  | ordinaryNontoral D => exact OrdinaryNontoral.relation target D
  | properLevi D => exact ProperLevi.relation target D
  | principal D => exact Principal.relation target D
  | middleExchanged D => exact MiddleExchanged.relation target D
  | coxeterNonreal D => exact CoxeterNonreal.relation target D
  | coxeterB2 D => exact CoxeterB2.relation target D
  | rationalCuspidal D => exact RationalCuspidal.relation target D
  | oddIsolated D => exact OddIsolated.relation target D
  | char2Equal D => exact Char2Equal.relation target D
  | char2Unequal D => exact Char2Unequal.relation target D

theorem source_condition {Target : Type} [Group Target]
    (hcases : ∀ chi : Irr Target, Nonempty (RawCase Target chi)) :
    CyclotomicSourceCondition Target := by
  apply IrrSourceConditionAssemblyR54.sourceCondition_of_irr_fullStabilizer
  intro chi
  obtain ⟨D⟩ := hcases chi
  exact full_stabilizer chi D

theorem has_source (S : NonabelianFiniteSimpleGroup.{0}) (C : FiniteUniversalCover S)
    (hcases : ∀ chi : Irr C.Carrier, Nonempty (RawCase C.Carrier chi)) :
    HasCyclotomicSource S := ⟨C, source_condition hcases⟩

end Feit.F4OriginalSourceConditionR54
