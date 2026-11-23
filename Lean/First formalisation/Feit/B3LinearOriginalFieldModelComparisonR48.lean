import Feit.B3LinearOriginalInducedResponseR48
import Feit.CyclotomicCharacterMatrixReturn
import Feit.RepresentationRangeBaseChangeR19

/-! The same original rational inducing line gives an actual model over K.
Its complexification is constructed on the literal coinduced carrier. Two
applications of the existing idempotent-range base-change equivalence select
first the original central A2 block and then its signed primitive range.
The resulting character comparison is an output. The two operator-conjugation
dictionaries identify the actual selected/sign idempotents; no arbitrary
ambient equivalence, trace equality or model outcome is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalFieldModelComparisonR48
open Representation B3LinearOriginalInducedResponseR48

variable {G : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ) = (c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B

abbrev fieldLine := coordinateScalarExtension (algebraMap ℚ K)
  (RationalLineInductionR32.rationalLine beta hbeta)
abbrev fieldSpace := Representation.coindV B.subtype (fieldLine B beta hbeta K)
abbrev fieldInduction := Representation.coind B.subtype (fieldLine B beta hbeta K)

local instance fieldSpaceAddCommGroup : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalSpaceAddCommGroup : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))

local instance fieldSpaceModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalSpaceModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

theorem fieldLine_complexification :
    coordinateScalarExtension (algebraMap K ℂ) (fieldLine B beta hbeta K) =
      linearCharacterRepresentation beta := by
  dsimp only [fieldLine]
  rw [coordinateScalarExtension_comp, ← IsScalarTower.algebraMap_eq ℚ K ℂ]
  exact RationalLineInductionR32.coordinate_extension beta hbeta

def originalComparison : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) (fieldInduction B beta hbeta K))
    (original B beta) := by
  have E := CoinducedRadicalBaseChangeR13.representationEquiv (F := ℂ)
    B.subtype (fieldLine B beta hbeta K)
  rw [fieldLine_complexification] at E
  exact E

variable
  (pK : IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (pC : IntertwiningMap (original B beta) (original B beta))
  (hpK : IsIdempotentElem pK) (hpC : IsIdempotentElem pC)
  (hshape : (originalComparison B beta hbeta K).toLinearEquiv.conj
    (pK.toLinearMap.baseChange ℂ) = pC.toLinearMap)

local instance selectedKAddCommGroup : AddCommGroup ↥pK.range.toSubmodule :=
  Submodule.addCommGroup pK.range.toSubmodule
local instance selectedCAddCommGroup : AddCommGroup ↥pC.range.toSubmodule :=
  Submodule.addCommGroup pC.range.toSubmodule

local instance selectedKModule : Module K ↥pK.range.toSubmodule :=
  Submodule.module pK.range.toSubmodule
local instance selectedCModule : Module ℂ ↥pC.range.toSubmodule :=
  Submodule.module pC.range.toSubmodule

def selectedComparison : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) pK.range.toRepresentation)
    pC.range.toRepresentation :=
  RepresentationRangeBaseChangeR19.literalEquiv
    (fieldInduction B beta hbeta K) (original B beta)
    (originalComparison B beta hbeta K) pK hpK pC hpC hshape

variable
  (fK : IntertwiningMap pK.range.toRepresentation pK.range.toRepresentation)
  (fC : IntertwiningMap pC.range.toRepresentation pC.range.toRepresentation)
  (hfK : IsIdempotentElem fK) (hfC : IsIdempotentElem fC)
  (hsign : (selectedComparison B beta hbeta K pK pC hpK hpC hshape).toLinearEquiv.conj
    (fK.toLinearMap.baseChange ℂ) = fC.toLinearMap)

local instance signKAddCommGroup : AddCommGroup ↥fK.range.toSubmodule :=
  Submodule.addCommGroup fK.range.toSubmodule
local instance signCAddCommGroup : AddCommGroup ↥fC.range.toSubmodule :=
  Submodule.addCommGroup fC.range.toSubmodule

local instance signKModule : Module K ↥fK.range.toSubmodule :=
  Submodule.module fK.range.toSubmodule
local instance signCModule : Module ℂ ↥fC.range.toSubmodule :=
  Submodule.module fC.range.toSubmodule

def signComparison : Representation.Equiv
    (IntegralReduction.baseChange (k := ℂ) fK.range.toRepresentation)
    fC.range.toRepresentation :=
  RepresentationRangeBaseChangeR19.literalEquiv pK.range.toRepresentation pC.range.toRepresentation
    (selectedComparison B beta hbeta K pK pC hpK hpC hshape) fK hfK fC hfC hsign

include hpK hpC hshape hfK hfC hsign in
/-- This is the hmodel of the original selected-field caller, now derived
for the literal K sign-range model on the same original induced module. -/
theorem original_model_character (g : G) :
    Representation.character (k := ℂ) (G := G) (V := ↥fC.range.toSubmodule)
      fC.range.toRepresentation g =
      (IntegralReduction.baseChange (k := ℂ) fK.range.toRepresentation).character g :=
  (congrFun (Representation.char_iso
    (signComparison B beta hbeta K pK pC hpK hpC hshape fK fC hfK hfC hsign)) g).symm

end Feit.B3LinearOriginalFieldModelComparisonR48
