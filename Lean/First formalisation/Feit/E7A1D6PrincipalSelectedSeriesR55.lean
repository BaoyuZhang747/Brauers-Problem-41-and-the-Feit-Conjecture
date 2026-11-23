import Feit.CarterOriginalSimpleFamilyR55
import Feit.E7A1D6PrincipalPowerSeriesR55

/-! Construct the five original positive-root-family fields once, then
apply the same generated-system consumer on that selected family.
Actual root/HC/matrix and nonlinear interpretation remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalSelectedSeriesR55
section Data
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterOriginalNormalizedHeckeInputR28 HeckePrescribedSplittingInputR28
open E7A1D6PrincipalFixedUpperR54 (complexLine)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k]
  (J : Finset I) (hJ : J ⊆ b.support) (theta : C.levi J →* ℚˣ)

local notation "rho" => linearCharacterRepresentation (complexLine theta)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ (rho)

local notation "family" => CarterOriginalSimpleFamilyR55.original_simple_family
  C (hBN) (root) (hg) (longest) J hJ (rho)

/-- Seven operator/matrix applicability fields on the ONE internally
selected positive simple-ray family. No root-family witness is an input. -/
structure SelectedData where
  A : (family).T → IntertwiningMap (Rind) (Rind)
  param : (family).T → ℚ
  hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
    J hJ (rho) (family).T (family).hT (family).hlin A param
  generatorIndex : (family).T ≃ Fin 7
  matrixEntries : ∀ i j, CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho)
    (family).T (family).hT (family).hlin i j =
      E7A1D6CoxeterApplicabilityR55.subsystemCoxeter (generatorIndex i) (generatorIndex j)
  hPower : CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
    (Fintype.card k) param
  hsplit : ∀ a : (family).T → ℕ, PrescribedSplittingInput
    (CarterGammaCoxeterSystemR18.system C (hBN) (root) (hg) (longest)
      J hJ (rho) (family).T (family).hT (family).hlin
      (family).hextreme (family).hgenerate)
    (Fintype.card k) a param

/-- Fill the five root-family fields from the single retained selection. -/
def original_power_data
    (data : SelectedData C hstruct hroot hlevi (k := k) J hJ theta) :
    E7A1D6PrincipalPowerSeriesR55.PowerData
      C hstruct hroot hlevi (k := k) J hJ theta :=
  { T := (family).T
    hT := (family).hT
    hlin := (family).hlin
    A := data.A
    param := data.param
    hfamily := data.hfamily
    generatorIndex := data.generatorIndex
    matrixEntries := data.matrixEntries
    hextreme := (family).hextreme
    hgenerate := (family).hgenerate
    hPower := data.hPower
    hsplit := data.hsplit }

end Data

section Caller
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54 (complexLine)
open E7OddConnectedInvolutionSeriesR39

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (S : Subgroup G)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)

open CentralQuotientFixedObstruction
open E7A1D6RawBranchesFullCoverR55 (NonlinearData)

variable (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  [S.Normal] [hLowerNormal : (lower F.phi S).Normal]
  (hcentral : Subgroup.centralizer (lower F.phi S : Set (Ambient F.phi)) = ⊥)
  (phi delta : MulAut S)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
  (fieldLift diagonalLift : Ambient F.phi)
  (hfield : ∀ s : S, SemidirectProduct.inl (phi s : G) =
    fieldLift * SemidirectProduct.inl (s : G) * fieldLift⁻¹)
  (hdiagonal : ∀ s : S, SemidirectProduct.inl (delta s : G) =
    diagonalLift * SemidirectProduct.inl (s : G) * diagonalLift⁻¹)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hAA : BrauerRealisationInput (⊤ : Subgroup (MulAut S)))
  (hSub : ∀ H : Subgroup (Ambient F.phi), BrauerRealisationInput H)
  (hASub : ∀ H : Subgroup (⊤ : Subgroup (MulAut S)), BrauerRealisationInput H)
  {U : Type} [Group U] [Finite U]
  (C0 : UniversalPerfectCentralCover U S) (hScenter : Subgroup.center S = ⊥)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcentral hLowerNormal
  hform hfield hdiagonal hAmbient hAA hSub hASub hScenter in
/- One actual positive simple-ray family is selected internally for each
original principal datum. All operator and matrix applicability is indexed
by that same selection. The nonlinear branch and prescribed-character
routing remain unchanged; actual family population is not asserted. -/
theorem original_series_from_selected_family
    {Gbar L : Type*} [Group Gbar] [CommGroup L]
    (Cbar : Subgroup Gbar) [Cbar.Normal] (Fbar : Gbar →* Gbar)
    (hfix : ∀ c ∈ Cbar, Fbar c = c) (hcentralBar : Cbar ≤ Subgroup.center Gbar)
    (f : L →* L) (mu : L →* Gbar) (hmu : Function.Injective mu)
    (hF : ∀ c, Fbar (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed Cbar Fbar hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : L, c * c = (a : L) →
      QuotientGroup.mk' Cbar (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : L, c * c = (a : L))
    (e : targetFixed Cbar Fbar hfix ≃* G)
    (hS : (fixedProjection Cbar Fbar hfix).range.map e.toMonoidHom = S)
    (sigma : MulAut (sourceFixed f))
    (hcov : ∀ a, F.phi (e (eta a)) = e (eta (sigma a)))
    (a0 : sourceFixed f) (ha0 : ¬IsSquare a0)
    (x0 y0 : G) (hx0 : x0 ∈ S) (hy0 : y0 ∈ S) (hxy0 : x0 * y0 ≠ y0 * x0)
    (ED EZ : Set (Irr G)) (epsilon : G ⧸ S →* ℂˣ)
    (hindex : Nat.card (G ⧸ S) = 2) (hne : epsilon ≠ 1)
    (hdisjoint : Disjoint ED EZ)
    (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)
    (EN : Set (Irr U))
    (labelsD : SeriesLabels ≃ ED) (labelsN : SeriesLabels ≃ EN)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr U,
      Irr.LiesAbove (S.subtype.comp C0.projection) theta chi → theta ∈ EN)
    (principalJ : Fin 2 → D6PrincipalLabels → Finset I)
    (principalSupport : ∀ a l, principalJ a l ⊆ b.support)
    (principalTheta : ∀ a l, C.levi (principalJ a l) →* ℚˣ)
    (principalCuspidal : ∀ a l, Cuspidal C (principalJ a l)
      (linearCharacterRepresentation (complexLine (principalTheta a l))))
    (principalInvariant : ∀ a l, ∀ z,
      principalTheta a l (lowerAction F.phi (C.levi (principalJ a l)) 1
        (F.levi_map (principalJ a l)) (Subgroup.one_mem _) z) = principalTheta a l z)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (principalHecke : ∀ a l,
      E7A1D6PrincipalSelectedSeriesR55.SelectedData C hstruct hroot hlevi (k := k)
        (principalJ a l) (principalSupport a l) (principalTheta a l))
    (principalOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (principalJ a l)))
        (standardInflated C (geo) (principalJ a l) (principalSupport a l)
          (linearCharacterRepresentation (complexLine (principalTheta a l))))).character
      ((labelsD (a, Sum.inl l)).val : G → ℂ) ≠ 0)
    (nonlinear : ∀ a : Fin 2, ∀ l : B2Labels,
      NonlinearData C hstruct hroot hlevi F S (labelsD (a, Sum.inr l)).val)
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  exact E7A1D6PrincipalPowerSeriesR55.original_series_from_principal_powers
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (S := S) (hconnected := hconnected) (hproduct := hproduct)
    (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (hcentral := hcentral)
    (phi := phi) (delta := delta) (hform := hform)
    (fieldLift := fieldLift) (diagonalLift := diagonalLift)
    (hfield := hfield) (hdiagonal := hdiagonal)
    (hAmbient := hAmbient) (hAA := hAA) (hSub := hSub) (hASub := hASub)
    (C0 := C0) (hScenter := hScenter)
    (Cbar := Cbar) (Fbar := Fbar) (hfix := hfix) (hcentralBar := hcentralBar)
    (f := f) (mu := mu) (hmu := hmu) (hF := hF) (eta := eta)
    (hproject := hproject) (hroots := hroots) (e := e) (hS := hS)
    (sigma := sigma) (hcov := hcov) (a0 := a0) (ha0 := ha0)
    (x0 := x0) (y0 := y0) (hx0 := hx0) (hy0 := hy0) (hxy0 := hxy0)
    (ED := ED) (EZ := EZ) (epsilon := epsilon) (hindex := hindex) (hne := hne)
    (hdisjoint := hdisjoint) (htwist := htwist) (EN := EN)
    (labelsD := labelsD) (labelsN := labelsN) (hSFTV := hSFTV)
    (principalJ := principalJ) (principalSupport := principalSupport)
    (principalTheta := principalTheta) (principalCuspidal := principalCuspidal)
    (principalInvariant := principalInvariant)
    (fieldInput := fieldInput)
    (principalHecke := fun a l => original_power_data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (J := principalJ a l) (hJ := principalSupport a l)
      (theta := principalTheta a l) (data := principalHecke a l))
    (principalOccurrence := principalOccurrence)
    (nonlinear := nonlinear) (chi0 := chi0) (hmember := hmember)

end Caller
end Feit.E7A1D6PrincipalSelectedSeriesR55
