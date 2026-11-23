import Feit.CarterConnectedCentreFixedPairR28
import Feit.F4MiddleLeviFixedPairGeometryR31
import Feit.F4MiddleLeviCharacterInertiaR30

/- Diagnostic only: no proof of the original conclusion is supplied. -/
set_option showPartialSyntaxErrors true
set_option pp.maxSteps 2000
set_option pp.all false
set_option pp.explicit false
set_option pp.proofs false
set_option trace.Elab.definition.header true
set_option trace.Elab.definition.value true

elab "resume31_assembly_stored_binders" : command => do
  let scope ← Lean.Elab.Command.getScope
  Lean.logInfo "ASSEMBLY_STORED_BINDERS_BEGIN"
  Lean.Elab.Command.liftTermElabM do
    Lean.Elab.Term.withAutoBoundImplicit do
      Lean.Elab.Term.elabBinders scope.varDecls fun xs => do
        Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
        Lean.logInfo m!"ASSEMBLY_STORED_BINDERS_END count={xs.size}"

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
  {base : P.Base} {D : BNSubgroups S} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hF : F.phi = gamma ^ 2)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))
  (w : D.W) (hw : pairStabilizes C J rho w) (hwne : w ≠ 1)
  (chars : Bool × Bool → Irr S) (hchars : Function.Injective chars)
  (hswap : ∀ (a b : Bool) (g : S), chars (b, a) (gamma g) = chars (a, b) g)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "Z" => standardInflated C (geo) J hJ rho

set_option Elab.async false

-- Invoke a predeclared command, avoiding run_cmd evaluation under stored binders.
resume31_assembly_stored_binders

#check C
#check F
#check chars

include Aut hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp
  Xi hext hAmbient hHP hF hw hwne hchars hswap in
def diagnostic_result_type (a b : Bool) (hne : a ≠ b)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character
      (chars (a, b) : S → ℂ) ≠ 0)
    (hfield : (chars (a, b)).field ≤ (sourceCharacter C J rho hirr).field) :
    Prop :=
    Nonempty (CyclotomicMatchedPairRealization S (chars (a, b)).realization
      (characterStabilizer (chars (a, b))))

#check diagnostic_result_type

end Feit.F4MiddleLeviMatchedAssemblyR31
