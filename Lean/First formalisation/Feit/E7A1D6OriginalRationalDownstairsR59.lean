import Feit.E7A1D6PrincipalHeckeSeriesR55
import Feit.E7A1D6NonlinearFieldDataR55
import Feit.E7A1D6NaturalActorR54

/-! Preserve the rational lower witness for the prescribed downstairs character
in the original connected A1D6 series. The principal and nonlinear matched
pairs are constructed by the retained R54 producers. The actual rational
source model and normalized Hecke data derive all field claims; no lower
character, pair, rational-beta assertion or full-image equality is an input.
The original family/root/isogeny/normal-form applicability remains explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalRationalDownstairsR59

/- A private transport of the already constructed witness. All three arguments
below are derived inside the public producer; no outcome premise is exported. -/
private theorem transport_rational_normal
    {A S0 : Type} [Group A] [Finite A] [Group S0]
    {K H : Subgroup A} [K.Normal] (spin : S0 ≃* K)
    (rho : OrdinaryIrreducibleCharacter S0)
    (Q : CyclotomicMatchedPairData K H (rho.pullbackOfEquiv spin.symm)
      (conjugationImage K))
    (himage : (conjugationImage K).map (MulAut.congr spin.symm).toMonoidHom = ⊤)
    (hfull : (⊤ : Subgroup (MulAut S0)) = rho.automorphismStabilizer)
    (hQ : Q.alpha.field = ⊥) :
    ∃ R : CyclotomicMatchedPairRealization S0 rho rho.automorphismStabilizer,
      R.pair.alpha.field = ⊥ := by
  let R := Q.realizationOfUpperTrace rho rho.automorphismStabilizer spin.symm
    (fun x => Q.upper_affords x) (himage.trans hfull)
  refine ⟨R, ?_⟩
  exact hQ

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
  (C0 : UniversalPerfectCentralCover U S)


include hconnected hproduct htwo hunramified hequal hG1 hG2 hcentral hLowerNormal
  hform hfield hdiagonal hAmbient hSub in
/-- The same nonlinear branch, now retaining its rational lower character on S.
The rationality follows from the original source trace and its actual restriction. -/
theorem original_nonlinear_rational_downstairs
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    {H0 : Type*} [Group H0] (chi : Irr G)
    (raw : E7A1D6NonlinearFieldDataR55.RawData C hstruct hroot hlevi F S chi)
    (source : E7A1D6NonlinearFieldDataR55.RationalSourceModel H0 raw.rho)
    (hecke : E7A1D6NonlinearHeckeFieldR55.HeckeData
      C hstruct hroot hlevi (k := k) raw.J raw.hJ raw.rho)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hchiS : ∀ s : S, chi (s : G) = rhoS.character s) :
    ∃ R : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer,
      R.pair.alpha.field = ⊥ := by
  letI : Fintype S := Fintype.ofFinite S
  letI : ((C.radical b raw.J).subgroupOf (C.parabolic b raw.J)).Normal :=
    ((geo).full raw.J raw.hJ).normal
  let data := E7A1D6NonlinearFieldDataR55.original_nonlinear_data
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (S := S) hconnected hproduct htwo hunramified hequal hG1 hG2
    fieldInput chi raw source hecke
  obtain ⟨Xhat, Q, hX, _hQ, hQfield, _hdimX, _hdimY, _hmodelX, _hmodelY⟩ :=
    E7A1D6OriginalNonlinearMatchedR54.original_nonlinear_pair
      C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
      F raw.J raw.hJ raw.rho raw.hirr raw.hcusp raw.Xi raw.hext
      hAmbient (hSub _) S raw.hUS raw.hSP raw.hproper hcentral
      raw.hirrS chi rhoS hchiS raw.hocc data.hSourceField data.hchiField
  let spin := CyclicLiftGeometryR14.lowerEquiv F.phi S
  have htop := E7MixedOriginalFullCoverR50.original_action_top
    spin phi delta hform fieldLift diagonalLift hfield hdiagonal
  have hXS (s : S) : Xhat.realization.character (spin s : Ambient F.phi) =
      rhoS.character s := by
    rw [Irr.realization_character]
    exact (hX (s : G)).trans (hchiS s)
  have hfull := E7A1D6NaturalActorR54.same_upper_full_stabilizer
    (lower F.phi S) spin phi delta hform fieldLift diagonalLift hfield hdiagonal
    rhoS Xhat.realization hXS
  have hQbot : Q.alpha.field = ⊥ := hQfield.trans
    (E7A1D6NonlinearSourceFieldR55.original_restricted_source_field
      source.psiQ source.pi source.kappa source.hkappa raw.rho source.htrace
      (Subgroup.inclusion (inf_le_left : C.levi raw.J ⊓ S ≤ C.levi raw.J)))
  exact transport_rational_normal spin rhoS Q htop hfull hQbot

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcentral hLowerNormal
  hform hfield hdiagonal hAmbient hAA hSub hASub in
/-- Manuscript(ii)'s prescribed downstairs character and rational lower witness.
The actual inflation membership routes to the same principal/nonlinear family;
the selected original producer constructs the pair and retains its lower field. -/
theorem original_series_rational_downstairs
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
      E7A1D6PrincipalRationalFieldR55.HeckeData C hstruct hroot hlevi (k := k)
        (principalJ a l) (principalSupport a l) (principalTheta a l) (principalW a l))
    (principalOccurrence : ∀ a l, Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b (principalJ a l)))
        (standardInflated C (geo) (principalJ a l) (principalSupport a l)
          (linearCharacterRepresentation (complexLine (principalTheta a l))))).character
      ((labelsD (a, Sum.inl l)).val : G → ℂ) ≠ 0)
    (nonlinearModel : Fin 2 → B2Labels → Type*)
    [∀ a l, Group (nonlinearModel a l)]
    (nonlinear : ∀ a : Fin 2, ∀ l : B2Labels,
      E7A1D6NonlinearFieldDataR55.RawData C hstruct hroot hlevi F S
        (labelsD (a, Sum.inr l)).val)
    (nonlinearSource : ∀ a : Fin 2, ∀ l : B2Labels,
      E7A1D6NonlinearFieldDataR55.RationalSourceModel
        (nonlinearModel a l) (nonlinear a l).rho)
    (nonlinearHecke : ∀ a : Fin 2, ∀ l : B2Labels,
      E7A1D6NonlinearHeckeFieldR55.HeckeData C hstruct hroot hlevi (k := k)
        (nonlinear a l).J (nonlinear a l).hJ (nonlinear a l).rho)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hmember : Irr.ofOrdinary (rhoS.pullback C0.projection C0.surjective) ∈ EN) :
    ∃ R : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer,
      R.pair.alpha.field = ⊥ := by
  obtain ⟨a, ha⟩ := E7A1D6PrescribedSeriesRoutingR55.prescribed_series_routes
    S ED EZ epsilon hindex hne hdisjoint htwist C0.projection C0.surjective
    EN labelsD labelsN hSFTV rhoS hmember
  rcases ha with ⟨l, hl⟩ | ⟨l, hl⟩
  · have hchi := E7A1D6PrincipalRationalFieldR55.original_principal_rational
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (J := principalJ a l) (hJ := principalSupport a l) (theta := principalTheta a l)
      (W0 := principalW a l) (hproduct := hproduct) (pin := pin)
      (fieldInput := fieldInput) (data := principalHecke a l)
      (chi := (labelsD (a, Sum.inl l)).val) (hocc := principalOccurrence a l)
    let data := E7A1D6PrincipalDiagonalDataR55.original_principal_data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (S := S) (labelsD (a, Sum.inl l)).val
      (principalJ a l) (principalSupport a l) (principalTheta a l)
      (principalCuspidal a l) (principalInvariant a l) hchi (principalOccurrence a l)
      Cbar Fbar hfix hcentralBar f mu hmu hF eta hproject hroots e hS sigma hcov
      hindex a0 ha0 x0 y0 hx0 hy0 hxy0
    letI : (E6LiteralNormalRestrictionR44.embedded
        (Subgroup.zpowers F.phi).subtype S).Normal := hLowerNormal
    obtain ⟨_Xhat, _hX, _hXF, R, hR, _hdegree⟩ :=
      E7A1D6PrincipalOriginalFullActorR54.exists_original_principal_full_actor
        C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
        F data.J data.hJ data.theta data.hcusp hAmbient (hSub _)
        data.hinv (labelsD (a, Sum.inl l)).val data.hchi data.hocc
        S data.Tdelta data.hTdelta data.hcover data.hproper rhoS hl
        hcentral phi delta hform fieldLift diagonalLift hfield hdiagonal
        hAA hSub hASub
    exact ⟨R, hR⟩
  · exact original_nonlinear_rational_downstairs
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (S := S) (hconnected := hconnected) (hproduct := hproduct)
      (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
      (hG1 := hG1) (hG2 := hG2) (hcentral := hcentral)
      (phi := phi) (delta := delta) (hform := hform)
      (fieldLift := fieldLift) (diagonalLift := diagonalLift)
      (hfield := hfield) (hdiagonal := hdiagonal)
      (hAmbient := hAmbient) (hSub := hSub)
      fieldInput (labelsD (a, Sum.inr l)).val (nonlinear a l)
      (nonlinearSource a l) (nonlinearHecke a l) rhoS hl

end Feit.E7A1D6OriginalRationalDownstairsR59
