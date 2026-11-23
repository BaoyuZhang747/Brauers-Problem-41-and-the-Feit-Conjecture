import Feit.E7A1D6PrescribedSeriesRoutingR55
import Feit.E7A1D6PrincipalOriginalFullCoverR54
import Feit.E7A1D6OriginalNonlinearFullCoverR54

/-! Original A1D6 two-branch composition for the prescribed cover character.
Each branch stores only the raw antecedents of its passed producer. The
series bijection constructs the descended character and both trace links;
the selected branch then constructs its matched pair internally. Population
of these raw dictionaries in the actual E7 model remains a separate task. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6RawBranchesFullCoverR55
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

/-- Raw principal occurrence and actual Tdelta geometry; no upper or pair. -/
structure PrincipalData (chi : Irr G) where
  J : Finset I
  hJ : J ⊆ b.support
  theta : C.levi J →* ℚˣ
  hcusp : Cuspidal C J (linearCharacterRepresentation (complexLine theta))
  hinv : ∀ l, theta (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
    (Subgroup.one_mem _) l) = theta l
  hchi : chi.field = ⊥
  hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (geo) J hJ (linearCharacterRepresentation (complexLine theta)))).character
    (chi : G → ℂ) ≠ 0
  Tdelta : Subgroup G
  hTdelta : ∀ a : Subgroup.zpowers F.phi, ∀ t, t ∈ Tdelta → a.val t ∈ Tdelta
  hcover : ∀ g : G, ∃ s ∈ S, ∃ t ∈ Tdelta, s * t = g
  hproper : S ⊓ Tdelta < S

/-- Raw D4-type occurrence with its single prescribed Levi extension Xi.
The restricted source may be nonlinear; no lower character or pair is stored. -/
structure NonlinearData (chi : Irr G) where
  J : Finset I
  hJ : J ⊆ b.support
  d : ℕ
  rho : Representation ℂ (C.levi J) (Fin d → ℂ)
  hirr : IsIrreducible rho
  hcusp : Cuspidal C J rho
  Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ)
  hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l
  hUS : C.radical b J ≤ S
  hSP : S ⊔ C.parabolic b J = ⊤
  hproper : C.parabolic b J < ⊤
  hirrS : IsIrreducible (rho.comp
    (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J)))
  hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (geo) J hJ rho)).character (chi : G → ℂ) ≠ 0
  hSourceField : (sourceCharacter C J rho hirr).field ≤
    characterField (Representation.character (rho.comp
      (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J))))
  hchiField : chi.field ≤ characterField (Representation.character (rho.comp
    (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J))))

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
/- The raw families are indexed by the original labels. Neither family
contains a finish function, matched pair, image equality or desired source. -/
theorem original_series_full_cover
    (ED EZ : Set (Irr G)) (epsilon : G ⧸ S →* ℂˣ)
    (hindex : Nat.card (G ⧸ S) = 2) (hne : epsilon ≠ 1)
    (hdisjoint : Disjoint ED EZ)
    (htwist : ∀ chi ∈ ED, chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ EZ)
    (EN : Set (Irr U))
    (labelsD : SeriesLabels ≃ ED) (labelsN : SeriesLabels ≃ EN)
    (hSFTV : ∀ chi ∈ ED, ∀ theta : Irr U,
      Irr.LiesAbove (S.subtype.comp C0.projection) theta chi → theta ∈ EN)
    (principal : ∀ a : Fin 2, ∀ l : D6PrincipalLabels,
      PrincipalData C hstruct hroot hlevi F S (labelsD (a, Sum.inl l)).val)
    (nonlinear : ∀ a : Fin 2, ∀ l : B2Labels,
      NonlinearData C hstruct hroot hlevi F S (labelsD (a, Sum.inr l)).val)
    (chi0 : OrdinaryIrreducibleCharacter U) (hmember : Irr.ofOrdinary chi0 ∈ EN) :
    Nonempty (CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer) := by
  letI : (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers F.phi).subtype S).Normal :=
    hLowerNormal
  obtain ⟨rhoS, hcoverTrace, a, hroutes⟩ :=
    E7A1D6PrescribedSeriesRoutingR55.prescribed_cover_series_routes
      S ED EZ epsilon hindex hne hdisjoint htwist C0.projection C0.surjective
      EN labelsD labelsN hSFTV chi0 hmember
  rcases hroutes with ⟨l, hchiS⟩ | ⟨l, hchiS⟩
  · let B := principal a l
    exact E7A1D6PrincipalOriginalFullCoverR54.original_principal_full_cover
      C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
      F B.J B.hJ B.theta B.hcusp hAmbient (hSub _) B.hinv
      (labelsD (a, Sum.inl l)).val B.hchi B.hocc S B.Tdelta B.hTdelta
      B.hcover B.hproper rhoS hchiS hcentral phi delta hform fieldLift diagonalLift
      hfield hdiagonal hAA hSub hASub C0 hScenter chi0 hcoverTrace
  · let B := nonlinear a l
    obtain ⟨Xhat, Q, hX, hQ, hQfield, hdimX, hdimY, hmodelX, hmodelY, R, hRF⟩ :=
      E7A1D6OriginalNonlinearFullCoverR54.original_nonlinear_full_cover
        C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
        F B.J B.hJ B.rho B.hirr B.hcusp B.Xi B.hext hAmbient (hSub _)
        S B.hUS B.hSP B.hproper hcentral B.hirrS
        (labelsD (a, Sum.inr l)).val rhoS hchiS B.hocc B.hSourceField B.hchiField
        phi delta hform fieldLift diagonalLift hfield hdiagonal
        C0 hScenter chi0 hcoverTrace
    exact ⟨R⟩

end Feit.E7A1D6RawBranchesFullCoverR55
