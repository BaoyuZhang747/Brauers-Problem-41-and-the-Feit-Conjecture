import Feit.CarterOriginalNormalizedFullHeckeR55
import Feit.E7A1D6PrincipalMatrixSeriesR55

/-! SAME original supported families construct their full Hecke realizations.
The prescribed-character caller retains the root model, seven original HC
fields, diagonal geometry and nonlinear dictionary. No full Phi or its
generator equation is supplied; actual root/HC population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalSupportedSeriesR55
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
  (W0 : Type*) [Group W0]

local notation "rho" => linearCharacterRepresentation (complexLine theta)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ (rho)

/-- Only the original supported generators and the
precise algebra-only splitting input and actual A1D6 generator entries;
no full algebra realization, generator-image equation, exceptional-component or parity outcome is a field. No constituent is a parameter. -/
structure SupportedData where
  T : Finset (X ⧸ C.rootSpan J)
  hT : ∀ q ∈ T, q ∈ relativeGamma C (hg) (longest) J (rho)
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))
  A : T → IntertwiningMap (Rind) (Rind)
  param : T → ℚ
  hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
    J hJ (rho) T hT hlin A param
  cs : CoxeterSystem (CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) T hT hlin) W0
  exponents : T → ℕ
  hscope : WeylParameterScope cs (Fintype.card k) exponents param
  hsplit : PrescribedSplittingInput cs (Fintype.card k) exponents param
  generatorIndex : T ≃ Fin 7
  matrixEntries : ∀ i j, CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) T hT hlin i j =
      E7A1D6CoxeterApplicabilityR55.subsystemCoxeter (generatorIndex i) (generatorIndex j)
  hextreme : ∀ q ∈ T,
    PositiveExtremeRayR17.ExtremePositiveRay (positiveRelativeGamma C (hg) (longest) J (rho)) q
  hgenerate : ∀ q ∈ positiveRelativeGamma C (hg) (longest) J (rho),
    FinitePositiveConeGeneratorsR17.NonnegativeCombination T q

/-- Construct the full algebra and its exact generator map from the SAME
supported family and original root geometry. -/
def original_matrix_data
    (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
      C hstruct hroot hlevi)
    (hproduct : ReducedWordProductSignature C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (pin : SplitFieldPinning C k) (hcusp : Cuspidal C J (rho))
    (data : SupportedData C hstruct hroot hlevi (k := k) J hJ theta W0) :
    E7A1D6PrincipalMatrixSeriesR55.MatrixData
      C hstruct hroot hlevi (k := k) J hJ theta W0 := by
  letI : IsIrreducible (rho) := linearCharacterRepresentation_irreducible _
  obtain ⟨ht, hu, he⟩ := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  have hwhole := hconnected.whole J hJ 1 (rho) inferInstance hcusp
  have hPhi := CarterOriginalNormalizedFullHeckeR55.exists_same_full_realization
    C (hBN) (root) (hg) (longest) ht hu he pin
    (hproduct hstruct) hstruct.2.2.2.2.2.2 hstruct hG1 hG2
    J hJ (rho) hcusp data.T data.hT data.hextreme data.hgenerate data.hlin
    hwhole data.A data.param data.hfamily
  let M := CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) data.T data.hT data.hlin
  have hfull : ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : data.T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (data.param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ]
        IntertwiningMap (Rind) (Rind),
      ∀ i : data.T, Phi (CoxeterHeckePresentationR2.generator ℂ M
        (fun j : data.T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
          (data.param j : (⊥ : IntermediateField ℚ ℂ))) i) = data.A i := by
    have hparam :
        (fun i : data.T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
          (data.param i : (⊥ : IntermediateField ℚ ℂ))) =
        (fun i : data.T => (data.param i : ℂ)) :=
      funext fun i => map_ratCast (algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ) (data.param i)
    rw [hparam]
    exact hPhi
  exact
    { T := data.T
      hT := data.hT
      hlin := data.hlin
      A := data.A
      param := data.param
      hfamily := data.hfamily
      cs := data.cs
      exponents := data.exponents
      hscope := data.hscope
      hsplit := data.hsplit
      generatorIndex := data.generatorIndex
      matrixEntries := data.matrixEntries
      Phi := Classical.choose hfull
      hgenerator := Classical.choose_spec hfull }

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
/- No principal torus, torus laws, descended character, pair or source
condition or principal-rationality conclusion is supplied. The exact
normalized supported families, raw extreme/generating roots and literal A1D6
entries construct the full Hecke algebra, then derive splitting applicability
and principal rationality internally. -/
theorem original_series_from_principal_support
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
    (principalW : Fin 2 → D6PrincipalLabels → Type)
    [∀ a l, Group (principalW a l)]
    (principalHecke : ∀ a l,
      E7A1D6PrincipalSupportedSeriesR55.SupportedData C hstruct hroot hlevi (k := k)
        (principalJ a l) (principalSupport a l) (principalTheta a l) (principalW a l))
    (principalOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (principalJ a l)))
        (standardInflated C (geo) (principalJ a l) (principalSupport a l)
          (linearCharacterRepresentation (complexLine (principalTheta a l))))).character
      ((labelsD (a, Sum.inl l)).val : G → ℂ) ≠ 0)
    (nonlinear : ∀ a : Fin 2, ∀ l : B2Labels,
      NonlinearData C hstruct hroot hlevi F S (labelsD (a, Sum.inr l)).val)
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  exact E7A1D6PrincipalMatrixSeriesR55.original_series_from_principal_matrix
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
    (fieldInput := fieldInput) (principalW := principalW)
    (principalHecke := fun a l => original_matrix_data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (J := principalJ a l) (hJ := principalSupport a l)
      (theta := principalTheta a l) (W0 := principalW a l)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (pin := pin) (hcusp := principalCuspidal a l) (data := principalHecke a l))
    (principalOccurrence := principalOccurrence)
    (nonlinear := nonlinear) (chi0 := chi0) (hmember := hmember)

end Caller
end Feit.E7A1D6PrincipalSupportedSeriesR55
