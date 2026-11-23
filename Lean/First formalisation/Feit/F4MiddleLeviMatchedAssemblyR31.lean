import Feit.CarterConnectedCentreFixedPairR28
import Feit.F4MiddleLeviFixedPairGeometryR31
import Feit.F4MiddleLeviCharacterInertiaR30

/-! Internal assembly on the original middle-Levi carrier. The actual
constituent enumeration, exceptional covariance, field containment and
occurrence are deduction seams supplied by the original Hecke construction;
they are not new published inputs and this adapter alone is not acceptance
of the two exchanged manuscript cases. The prescribed Xi is retained. -/
noncomputable section
namespace Feit.F4MiddleLeviMatchedAssemblyR31
open Representation EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 CarterConnectedCentreFixedPairR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (Aut : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr

variable {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups (fixed sigma (2 * f))} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = (automorphism sigma (2 * f) hr) ^ 2)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))
  (w : D.W) (hw : pairStabilizes C J rho w) (hwne : w ≠ 1)
  (chars : Bool × Bool → Irr (fixed sigma (2 * f))) (hchars : Function.Injective chars)
  (hswap : ∀ (a b : Bool) (g : (fixed sigma (2 * f))), chars (b, a) ((automorphism sigma (2 * f) hr) g) = chars (a, b) g)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "Z" => standardInflated C (geo) J hJ rho

set_option Elab.async false

include Aut hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp
  Xi hext hAmbient hHP hF hw hwne hchars hswap in
theorem realization_of_derived_data (a b : Bool) (hne : a ≠ b)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character
      (chars (a, b) : S → ℂ) ≠ 0)
    (hfield : (chars (a, b)).field ≤ (sourceCharacter C J rho hirr).field) :
    Nonempty (CyclotomicMatchedPairRealization S (chars (a, b)).realization
      (characterStabilizer (chars (a, b)))) := by
  classical
  obtain ⟨Xhat, U, hX, hinv, hU, hmul, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP (chars (a, b)) hocc
  have hproper : C.parabolic base J < ⊤ :=
    F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
      C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct) (geo) pin
      J hJ rho w hw hwne
  have hdisjoint : Subgroup.zpowers F.phi ⊓ (MulAut.conj : S →* MulAut S).range = ⊥ := by
    rw [hF]
    exact F4MiddleLeviFixedPairGeometryR31.square_outer_inf_inner_eq_bot sigma f hr Aut
  obtain ⟨M, _, _, _⟩ := hmatched hdisjoint
    (F4MiddleLeviFixedPairGeometryR31.center_eq_bot sigma f hr Aut) hproper hfield
  refine ⟨{
    ambient := Ambient F.phi
    normal := normal F.phi
    lower := carrier F.phi (C.parabolic base J) 1
    normalEquiv := (normalEquiv F.phi).symm
    actionGroup := conjugationImage (normal F.phi)
    pair := M
    action_image := ?_ }⟩
  rw [hF]
  exact F4MiddleLeviCharacterInertiaR30.mixed_action_image
    sigma f hr Aut chars hchars hswap a b hne

#check realization_of_derived_data

end Feit.F4MiddleLeviMatchedAssemblyR31
