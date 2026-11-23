import Feit.E7A1D6RationalSourceSeriesR56
import Feit.E7A1D6OriginalHCLabelsR55

/-! Select both character families through ONE actual Harish-Chandra
parameter embedding. Membership, injectivity and separation derive from this
same map. HC occurrences refer to its exact characters. Surjectivity is not an
input: the retained argument proves exhaustion using independent Jordan
cardinality. No arbitrary Jordan/HC label compatibility is asserted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E7A1D6HCSelectedSeriesR56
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
theorem original_series_from_hc_selected_characters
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
    (hcParameters : SeriesLabels ↪ ED)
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
      ((hcParameters (a, Sum.inl l)).val : G → ℂ) ≠ 0)
    (nonlinearModel : Type)
    [Group nonlinearModel]
    (nonlinearJ : Finset I)
    (nonlinearSupport : nonlinearJ ⊆ b.support)
    (nonlinearDim : ℕ)
    (nonlinearPsiQ : Representation ℚ (nonlinearModel)
      (Fin (nonlinearDim) → ℚ))
    (nonlinearPi : C.levi (nonlinearJ) →* nonlinearModel)
    {LeviGeom AdjointGeom : Type} [Group LeviGeom] [Group AdjointGeom]
    (adjointQ : LeviGeom →* AdjointGeom)
    (leviF : LeviGeom →* LeviGeom) (adjointF : AdjointGeom →* AdjointGeom)
    (adjointFcov : ∀ x, adjointQ (leviF x) = adjointF (adjointQ x))
    (adjointQsurjective : Function.Surjective adjointQ)
    (Fbase K : Type) [Field Fbase] [Fintype Fbase] [Field K] [Algebra Fbase K]
    [IsAlgClosed K]
    (centerModel : Grp (Over (Spec (CommRingCat.of K)))) (centerF : End centerModel)
    (eCenter : (AlgebraicSchemeActionR8.base K ⟶ centerModel.X) ≃* adjointQ.ker)
    (centerForward : ∀ z,
      (eCenter (GroupSchemeFixedPointActionR8.pointEnd K centerF z) : LeviGeom) =
        leviF (eCenter z))
    (langInput : FiniteModelSteinbergGeneralR11.LangStatement)
    (centerDomain : FiniteModelSteinbergR11.Domain Fbase K centerModel centerF)
    (eLevi : C.levi nonlinearJ ≃* E8RealOddOriginalFixedQuotientR50.fixed leviF)
    (eAdjoint : E8RealOddOriginalFixedQuotientR50.fixed adjointF ≃* nonlinearModel)
    (nonlinearPi_eq : nonlinearPi = E7A1D6OriginalAdjointProjectionR56.originalProjection
      adjointQ leviF adjointF adjointFcov eLevi eAdjoint)
    (nonlinearKappa : C.levi (nonlinearJ) →* ℂˣ)
    (nonlinearSquare : ∀ z, nonlinearKappa z ^ 2 = 1)
    (nonlinearRadicals : Finset I → Subgroup (nonlinearModel))
    (nonlinearRadicalMap : ∀ K, K ⊂ nonlinearJ →
      ((C.radical b K).subgroupOf (C.levi (nonlinearJ))).map
        (nonlinearPi) = nonlinearRadicals K)
    (nonlinearAdjointCuspidal : ∀ K, K ⊂ nonlinearJ →
      ∀ v : Fin (nonlinearDim) → ℂ,
      (∀ u : nonlinearRadicals K,
        coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ) u.val v = v) →
        v = 0)
    (nonlinearField : MulAut (nonlinearModel))
    (nonlinearFpPower : ∀ z,
      nonlinearKappa (lowerAction F.phi (C.levi (nonlinearJ)) 1
        (F.levi_map (nonlinearJ)) (Subgroup.one_mem _) z) = nonlinearKappa z ^ p)
    (positiveLevi : LeviGeom →* LeviGeom)
    (positiveAdjoint : AdjointGeom →* AdjointGeom)
    (positiveQuotient : ∀ x, adjointQ (positiveLevi x) = positiveAdjoint (adjointQ x))
    (positiveLeviModel : ∀ z,
      (eLevi (lowerAction F.phi (C.levi nonlinearJ) 1
        (F.levi_map nonlinearJ) (Subgroup.one_mem _) z)).val =
        positiveLevi (eLevi z).val)
    (positiveAdjointModel : ∀ z,
      (eAdjoint.symm (nonlinearField z)).val = positiveAdjoint (eAdjoint.symm z).val)
    (adjointPsi : Irr nonlinearModel)
    (adjointUnipotentCuspidal : Irr nonlinearModel → Prop)
    (adjointPsiMember : adjointUnipotentCuspidal adjointPsi)
    (adjointPsiUnique : ∀ tau, adjointUnipotentCuspidal tau → tau = adjointPsi)
    (adjointPsiFieldStable : ∀ tau, adjointUnipotentCuspidal tau →
      adjointUnipotentCuspidal (Irr.domainConjugate nonlinearField tau))
    (adjointPsiTrace : (coordinateScalarExtension (algebraMap ℚ ℂ) nonlinearPsiQ).character =
      (adjointPsi : nonlinearModel → ℂ))
    (nonlinearUnipotentRestrictedIrreducible : IsIrreducible
      ((coordinateScalarExtension (algebraMap ℚ ℂ) (nonlinearPsiQ)).comp
        ((nonlinearPi).comp
          (Subgroup.inclusion
            (inf_le_left : C.levi (nonlinearJ) ⊓ S ≤ C.levi (nonlinearJ))))))
    (nonlinearOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (nonlinearJ)))
        (standardInflated C (geo) (nonlinearJ) (nonlinearSupport)
          (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (nonlinearPsiQ) (nonlinearPi) (nonlinearKappa)))).character
      ((hcParameters (a, Sum.inr l)).val : G → ℂ) ≠ 0)
    (nonlinearHecke : 
      E7A1D6NonlinearHeckeFieldR55.HeckeData C hstruct hroot hlevi (k := k)
        (nonlinearJ) (nonlinearSupport) (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (nonlinearPsiQ) (nonlinearPi) (nonlinearKappa)))
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  let labelsD := hcParameters
  let principalCharacter : (Fin 2 × D6PrincipalLabels) → Irr G :=
    fun x => (labelsD (x.1, Sum.inl x.2)).val
  let nonlinearCharacter : (Fin 2 × B2Labels) → Irr G :=
    fun x => (labelsD (x.1, Sum.inr x.2)).val
  have principalMember : ∀ x, principalCharacter x ∈ ED :=
    fun x => (labelsD (x.1, Sum.inl x.2)).property
  have nonlinearMember : ∀ x, nonlinearCharacter x ∈ ED :=
    fun x => (labelsD (x.1, Sum.inr x.2)).property
  have principalInjective : Function.Injective principalCharacter := by
    intro x y h
    have he : labelsD (x.1, Sum.inl x.2) = labelsD (y.1, Sum.inl y.2) := Subtype.ext h
    have hi := labelsD.injective he
    apply Prod.ext
    · exact congrArg (fun z : SeriesLabels => z.1) hi
    · exact Sum.inl.inj (congrArg (fun z : SeriesLabels => z.2) hi)
  have nonlinearInjective : Function.Injective nonlinearCharacter := by
    intro x y h
    have he : labelsD (x.1, Sum.inr x.2) = labelsD (y.1, Sum.inr y.2) := Subtype.ext h
    have hi := labelsD.injective he
    apply Prod.ext
    · exact congrArg (fun z : SeriesLabels => z.1) hi
    · exact Sum.inr.inj (congrArg (fun z : SeriesLabels => z.2) hi)
  have distinctSupports : ∀ x y, principalCharacter x ≠ nonlinearCharacter y := by
    intro x y h
    have he : labelsD (x.1, Sum.inl x.2) = labelsD (y.1, Sum.inr y.2) := Subtype.ext h
    have hi : (Sum.inl x.2 : D6PrincipalLabels ⊕ B2Labels) = Sum.inr y.2 :=
      congrArg (fun z : SeriesLabels => z.2) (labelsD.injective he)
    cases hi
  exact E7A1D6RationalSourceSeriesR56.original_series_from_prescribed_rational_source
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
    (nonlinearModel := nonlinearModel)
    (nonlinearJ := nonlinearJ)
    (nonlinearSupport := nonlinearSupport)
    (nonlinearDim := nonlinearDim)
    (nonlinearPsiQ := nonlinearPsiQ)
    (nonlinearPi := nonlinearPi)
    (adjointQ := adjointQ) (leviF := leviF) (adjointF := adjointF)
    (adjointFcov := adjointFcov) (adjointQsurjective := adjointQsurjective)
    (Fbase := Fbase) (K := K) (centerModel := centerModel) (centerF := centerF)
    (eCenter := eCenter) (centerForward := centerForward)
    (langInput := langInput) (centerDomain := centerDomain)
    (eLevi := eLevi) (eAdjoint := eAdjoint) (nonlinearPi_eq := nonlinearPi_eq)
    (nonlinearKappa := nonlinearKappa)
    (nonlinearSquare := nonlinearSquare)
    (nonlinearRadicals := nonlinearRadicals)
    (nonlinearRadicalMap := nonlinearRadicalMap)
    (nonlinearAdjointCuspidal := nonlinearAdjointCuspidal)
    (nonlinearField := nonlinearField)
    (nonlinearFpPower := nonlinearFpPower)
    (positiveLevi := positiveLevi) (positiveAdjoint := positiveAdjoint)
    (positiveQuotient := positiveQuotient) (positiveLeviModel := positiveLeviModel)
    (positiveAdjointModel := positiveAdjointModel)
    (adjointPsi := adjointPsi) (adjointUnipotentCuspidal := adjointUnipotentCuspidal)
    (adjointPsiMember := adjointPsiMember) (adjointPsiUnique := adjointPsiUnique)
    (adjointPsiFieldStable := adjointPsiFieldStable) (adjointPsiTrace := adjointPsiTrace)
    (nonlinearUnipotentRestrictedIrreducible := nonlinearUnipotentRestrictedIrreducible)
    (nonlinearHecke := nonlinearHecke)
    (nonlinearOccurrence := fun a l => nonlinearOccurrence a l)
    (chi0 := chi0) (hmember := hmember)

end Caller
end Feit.E7A1D6HCSelectedSeriesR56
