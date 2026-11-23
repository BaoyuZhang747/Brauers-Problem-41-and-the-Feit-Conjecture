import Feit.E7A1D6CuspidalSourceSeriesR56
import Feit.E7A1D6OriginalLowerExtensionR56

/-! Construct every nonlinear lower extension from the SAME rational
adjoint source, quotient and quadratic line. Positive field power and
adjoint source invariance supply the literal lambda invariance; the retained
cyclic extension theorem supplies Xi on the same coordinate space. All
original source, radical, HC/Jordan/cover identifications stay explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6LowerExtensionSeriesR56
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
/- Construct the SAME nonlinear representation and its raw data internally;
all remaining original root/HC/label applicability data stay explicit. -/
theorem original_series_from_constructed_lower_extensions
    (hp2 : p.Coprime 2)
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
    (hpoint : e (eta a0) ∈ D.T)
    (x0 y0 : G) (hx0 : x0 ∈ S) (hy0 : y0 ∈ S) (hxy0 : x0 * y0 ≠ y0 * x0)
    (ED EZ : Set (Irr G)) (epsilon : G ⧸ S →* ℂˣ)
    (hindex : Nat.card (G ⧸ S) = 2) (hne : epsilon ≠ 1)
    (hdisjoint : Disjoint ED EZ)
    (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)
    (EN : Set (Irr U))
    {A1G D6G CentralD CentralN : Type*}
    [Group A1G] [Group D6G] [Group CentralD] [Group CentralN]
    [Finite A1G] [Finite D6G] [Finite CentralD] [Finite CentralN]
    (UA : Set (Irr A1G)) (UB : Set (Irr D6G))
    (UD : Set (Irr CentralD)) (UN : Set (Irr CentralN))
    (a1 : Fin 2 ≃ UA) (d6 : (D6PrincipalLabels ⊕ B2Labels) ≃ UB)
    (isogenyD : (UA × UB) ≃ UD) (isogenyN : (UA × UB) ≃ UN)
    (jordanD : ED ≃ UD) (jordanN : EN ≃ UN)
    (principalCharacter : (Fin 2 × D6PrincipalLabels) → Irr G)
    (nonlinearCharacter : (Fin 2 × B2Labels) → Irr G)
    (principalMember : ∀ x, principalCharacter x ∈ ED)
    (nonlinearMember : ∀ x, nonlinearCharacter x ∈ ED)
    (principalInjective : Function.Injective principalCharacter)
    (nonlinearInjective : Function.Injective nonlinearCharacter)
    (distinctSupports : ∀ x y, principalCharacter x ≠ nonlinearCharacter y)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr U,
      Irr.LiesAbove (S.subtype.comp C0.projection) theta chi → theta ∈ EN)
    (theta : C.levi ∅ →* ℚˣ)
    (hsquare : ∀ l, theta l ^ 2 = 1)
    (hFp : ∀ l, theta (lowerAction F.phi (C.levi ∅) 1 (F.levi_map ∅)
      (Subgroup.one_mem _) l) = theta l ^ p)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (principalHecke : E7A1D6PrincipalSelectedSeriesR55.SelectedData
      C hstruct hroot hlevi (k := k) ∅ (Finset.empty_subset _) theta)
    (principalOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b ∅))
        (standardInflated C (geo) ∅ (Finset.empty_subset _)
          (linearCharacterRepresentation (complexLine theta)))).character
      (principalCharacter (a, l) : G → ℂ) ≠ 0)
    (nonlinearModel : Fin 2 → B2Labels → Type*)
    [∀ a l, Group (nonlinearModel a l)]
    (nonlinearJ : Fin 2 → B2Labels → Finset I)
    (nonlinearSupport : ∀ a l, nonlinearJ a l ⊆ b.support)
    (nonlinearDim : Fin 2 → B2Labels → ℕ)
    (nonlinearPsiQ : ∀ a l, Representation ℚ (nonlinearModel a l)
      (Fin (nonlinearDim a l) → ℚ))
    (nonlinearPi : ∀ a l, C.levi (nonlinearJ a l) →* nonlinearModel a l)
    (nonlinearSurjective : ∀ a l, Function.Surjective (nonlinearPi a l))
    (nonlinearKappa : ∀ a l, C.levi (nonlinearJ a l) →* ℂˣ)
    (nonlinearSquare : ∀ a l z, nonlinearKappa a l z ^ 2 = 1)
    (nonlinearIrreducible : ∀ a l, IsIrreducible
      (coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ a l)))
    (nonlinearRadicals : ∀ a l, Finset I → Subgroup (nonlinearModel a l))
    (nonlinearRadicalMap : ∀ a l K, K ⊂ nonlinearJ a l →
      ((C.radical b K).subgroupOf (C.levi (nonlinearJ a l))).map
        (nonlinearPi a l) = nonlinearRadicals a l K)
    (nonlinearAdjointCuspidal : ∀ a l K, K ⊂ nonlinearJ a l →
      ∀ v : Fin (nonlinearDim a l) → ℂ,
      (∀ u : nonlinearRadicals a l K,
        coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ a l) u.val v = v) →
        v = 0)
    (nonlinearField : ∀ a l, MulAut (nonlinearModel a l))
    (nonlinearFpPower : ∀ a l z,
      nonlinearKappa a l (lowerAction F.phi (C.levi (nonlinearJ a l)) 1
        (F.levi_map (nonlinearJ a l)) (Subgroup.one_mem _) z) = nonlinearKappa a l z ^ p)
    (nonlinearCovariance : ∀ a l z,
      nonlinearPi a l (lowerAction F.phi (C.levi (nonlinearJ a l)) 1
        (F.levi_map (nonlinearJ a l)) (Subgroup.one_mem _) z) =
        nonlinearField a l (nonlinearPi a l z))
    (nonlinearPsiInvariant : ∀ a l z,
      (coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ a l)).character
        (nonlinearField a l z) =
      (coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ a l)).character z)
    (nonlinearUnipotentRestrictedIrreducible : ∀ a l, IsIrreducible
      ((coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ a l)).comp
        ((nonlinearPi a l).comp
          (Subgroup.inclusion
            (inf_le_left : C.levi (nonlinearJ a l) ⊓ S ≤ C.levi (nonlinearJ a l))))))
    (nonlinearOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (nonlinearJ a l)))
        (standardInflated C (geo) (nonlinearJ a l) (nonlinearSupport a l)
          (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (nonlinearPsiQ a l) (nonlinearPi a l) (nonlinearKappa a l)))).character
      (nonlinearCharacter (a, l) : G → ℂ) ≠ 0)
    (nonlinearHecke : ∀ a l,
      E7A1D6NonlinearHeckeFieldR55.HeckeData C hstruct hroot hlevi (k := k)
        (nonlinearJ a l) (nonlinearSupport a l) (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (nonlinearPsiQ a l) (nonlinearPi a l) (nonlinearKappa a l)))
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  classical
  have hXi (a : Fin 2) (l : B2Labels) :
      ∃ Xi : Representation ℂ (carrier F.phi (C.levi (nonlinearJ a l)) 1)
          (Fin (nonlinearDim a l) → ℂ),
        ∀ z : C.levi (nonlinearJ a l),
          Xi (lowerHom F.phi (C.levi (nonlinearJ a l)) 1 z) =
            E7A1D6ConstructedNonlinearSourceR55.original_representation
              (nonlinearPsiQ a l) (nonlinearPi a l) (nonlinearKappa a l) z :=
    E7A1D6OriginalLowerExtensionR56.original_nonlinear_extension
      C F (nonlinearJ a l) (nonlinearPsiQ a l) (nonlinearPi a l)
      (nonlinearKappa a l) (nonlinearField a l) hp2 (nonlinearSquare a l)
      (nonlinearFpPower a l) (nonlinearCovariance a l) (nonlinearPsiInvariant a l)
      (nonlinearSurjective a l) (nonlinearIrreducible a l)
  let nonlinearXi := fun a l => Classical.choose (hXi a l)
  have nonlinearExtension := fun a l => Classical.choose_spec (hXi a l)
  exact E7A1D6CuspidalSourceSeriesR56.original_series_from_cuspidal_sources
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (S := S) (hconnected := hconnected) (hproduct := hproduct)
    (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (hcentral := hcentral)
    (phi := phi) (delta := delta) (hform := hform)
    (fieldLift := fieldLift) (diagonalLift := diagonalLift)
    (hfield := hfield) (hdiagonal := hdiagonal)
    (hAmbient := hAmbient) (hAA := hAA) (hSub := hSub) (hASub := hASub)
    (C0 := C0) (hScenter := hScenter)
    (hp2 := hp2) (hpoint := hpoint)
    (Cbar := Cbar) (Fbar := Fbar) (hfix := hfix) (hcentralBar := hcentralBar)
    (f := f) (mu := mu) (hmu := hmu) (hF := hF) (eta := eta)
    (hproject := hproject) (hroots := hroots) (e := e) (hS := hS)
    (sigma := sigma) (hcov := hcov) (a0 := a0) (ha0 := ha0)
    (x0 := x0) (y0 := y0) (hx0 := hx0) (hy0 := hy0) (hxy0 := hxy0)
    (ED := ED) (EZ := EZ) (epsilon := epsilon) (hindex := hindex) (hne := hne)
    (hdisjoint := hdisjoint) (htwist := htwist) (EN := EN)
    (UA := UA) (UB := UB) (UD := UD) (UN := UN) (a1 := a1) (d6 := d6)
    (isogenyD := isogenyD) (isogenyN := isogenyN) (jordanD := jordanD) (jordanN := jordanN)
    (principalCharacter := principalCharacter) (nonlinearCharacter := nonlinearCharacter)
    (principalMember := principalMember) (nonlinearMember := nonlinearMember)
    (principalInjective := principalInjective) (nonlinearInjective := nonlinearInjective)
    (distinctSupports := distinctSupports) (hSFTV := hSFTV)
    (theta := theta) (hsquare := hsquare) (hFp := hFp)
    (fieldInput := fieldInput) (principalHecke := principalHecke)
    (principalOccurrence := fun a l => principalOccurrence a l)
    (nonlinearModel := nonlinearModel) (nonlinearJ := nonlinearJ)
    (nonlinearSupport := nonlinearSupport) (nonlinearDim := nonlinearDim)
    (nonlinearPsiQ := nonlinearPsiQ) (nonlinearPi := nonlinearPi)
    (nonlinearSurjective := nonlinearSurjective) (nonlinearKappa := nonlinearKappa)
    (nonlinearSquare := nonlinearSquare) (nonlinearIrreducible := nonlinearIrreducible)
    (nonlinearRadicals := nonlinearRadicals) (nonlinearRadicalMap := nonlinearRadicalMap)
    (nonlinearAdjointCuspidal := nonlinearAdjointCuspidal)
    (nonlinearXi := nonlinearXi)
    (nonlinearExtension := nonlinearExtension)
    (nonlinearUnipotentRestrictedIrreducible := nonlinearUnipotentRestrictedIrreducible)
    (nonlinearOccurrence := fun a l => nonlinearOccurrence a l) (nonlinearHecke := nonlinearHecke)
    (chi0 := chi0) (hmember := hmember)

end Caller
end Feit.E7A1D6LowerExtensionSeriesR56
