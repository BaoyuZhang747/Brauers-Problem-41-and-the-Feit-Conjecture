import Feit.E7A1D6NonlinearHeckeFieldR55
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.IntervalCases

/-! Transport the published A1 times B2 identification on the SAME positive
relative generators into the actual Carter product-order matrix. The original
classification and generator identification remain explicit; only their
product-order consequence is proved here. General-q normalized operators,
oriented parameter powers and prescribed splitting inputs remain unchanged. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalRelativeGeneratorsR57
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterOriginalNormalizedHeckeInputR28 HeckePrescribedSplittingInputR28

/-- The independent A1 transposition and two adjacent square reflections.
The B2 action is on coordinates 2,3,4,5; the independent A1 acts on 0,1. -/
def standardGenerator : Fin 3 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 1, Equiv.swap 2 4, Equiv.swap 2 3 * Equiv.swap 4 5]

theorem standard_product_order (i j : Fin 3) :
    orderOf (standardGenerator i * standardGenerator j) =
      E7A1B2CoxeterApplicabilityR55.relativeCoxeter i j := by
  fin_cases i <;> fin_cases j
  all_goals
    apply (orderOf_eq_iff (by decide)).mpr
    constructor
    · decide
    · intro m hm hmpos
      norm_num [E7A1B2CoxeterApplicabilityR55.relativeCoxeter] at hm
      first | omega | (interval_cases m <;> decide)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k]
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "family" => CarterOriginalSimpleFamilyR55.original_simple_family
  C (hBN) (root) (hg) (longest) J hJ rho
local notation "s" => CarterGammaSimpleReflectionPairsR17.simpleReflection
  C (hBN) (root) (hg) (longest) J rho
    (CarterOriginalSimpleFamilyR55.SimpleFamily.T (family))
    (CarterOriginalSimpleFamilyR55.SimpleFamily.hT (family))
local notation "H" => InvolutionWordLengthR17.generated (s)
local notation "gen" => CarterGammaCoxeterPresentationR17.generator
  C (hBN) (root) (hg) (longest) J rho
    (CarterOriginalSimpleFamilyR55.SimpleFamily.T (family))
    (CarterOriginalSimpleFamilyR55.SimpleFamily.hT (family))

/-- Only the same-generator identification is needed; a published isomorphism
can supply this injective hom without any new normalizer classification. -/
theorem matrix_entries
    (e : (family).T ≃ Fin 3)
    (model : (H) →* Equiv.Perm (Fin 6))
    (hinj : Function.Injective model)
    (hsimple : ∀ i, model ((gen) i) = standardGenerator (e i))
    (i j : (family).T) :
    (CarterGammaCoxeterPresentationR17.matrix C (hBN) (root) (hg) (longest)
      J rho (family).T (family).hT (family).hlin) i j =
      E7A1B2CoxeterApplicabilityR55.relativeCoxeter (e i) (e j) := by
  change orderOf ((s) i * (s) j) = _
  have hsub := orderOf_injective (H).subtype Subtype.val_injective ((gen) i * (gen) j)
  have hmodel := orderOf_injective model hinj ((gen) i * (gen) j)
  calc
    orderOf ((s) i * (s) j) = orderOf ((gen) i * (gen) j) := hsub
    _ = orderOf (model ((gen) i * (gen) j)) := hmodel.symm
    _ = orderOf (standardGenerator (e i) * standardGenerator (e j)) := by
      rw [map_mul, hsimple, hsimple]
    _ = _ := standard_product_order (e i) (e j)

/-- Construct the retained Hecke data on one selected original family. -/
def heckeData
    (A : (family).T → IntertwiningMap (Rind) (Rind))
    (param : (family).T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      J hJ rho (family).T (family).hT (family).hlin A param)
    (e : (family).T ≃ Fin 3)
    (model : (H) →* Equiv.Perm (Fin 6))
    (hinj : Function.Injective model)
    (hsimple : ∀ i, model ((gen) i) = standardGenerator (e i))
    (hPower : CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
      (Fintype.card k) param)
    (hsplit : ∀ a : (family).T → ℕ,
      PrescribedSplittingInput (CarterGammaCoxeterSystemR18.system
        C (hBN) (root) (hg) (longest) J hJ rho (family).T (family).hT
        (family).hlin (family).hextreme (family).hgenerate)
        (Fintype.card k) a param) :
    E7A1D6NonlinearHeckeFieldR55.HeckeData C hstruct hroot hlevi (k := k) J hJ rho where
  A := A
  param := param
  hfamily := hfamily
  generatorIndex := e
  matrixEntries := matrix_entries C hstruct hroot hlevi J hJ rho e model hinj hsimple
  hPower := hPower
  hsplit := hsplit

end Feit.E7A1D6OriginalRelativeGeneratorsR57
