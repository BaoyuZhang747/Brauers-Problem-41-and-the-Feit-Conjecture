import Feit.E7A1D6OriginalNonlinearMatchedR54
import Feit.E7MixedOriginalFullCoverR50

/-! Same nonlinear A1D6 pair on the prescribed universal cover.
One original raw HC call constructs Xhat and the actual smaller-S pair.
The same original field/diagonal lifts derive full action; retained R50
pullback transports that exact pair, preserving its nonlinear lower field.
Raw population, cover applicability and all84 exhaustion remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalNonlinearFullCoverR54
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower lowerEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)

variable (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))


local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "YP" => inflatedCharacter C F J hJ rho hirr Xi hext (geo)


include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp in
/- Neither Xhat, a matched pair nor a full-image equality is a raw input. -/
theorem original_nonlinear_full_cover
    (S : Subgroup G) [(lower F.phi S).Normal]
    (hUS : C.radical b J ≤ S) (hSP : S ⊔ C.parabolic b J = ⊤)
    (hproper : C.parabolic b J < ⊤)
    (hcentral : Subgroup.centralizer (lower F.phi S : Set (Ambient F.phi)) = ⊥)
    (hirrS : IsIrreducible (rho.comp
      (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J))))
    (chi : Irr G) (thetaS : OrdinaryIrreducibleCharacter S)
    (hchiS : ∀ s : S, chi (s : G) = thetaS.character s)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ rho)).character (chi : G → ℂ) ≠ 0)
    (hSourceField : (sourceCharacter C J rho hirr).field ≤ characterField (Representation.character
      (rho.comp (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J)))))
    (hchiField : chi.field ≤ characterField (Representation.character
      (rho.comp (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J)))))
    (phi delta : MulAut S)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (fieldLift diagonalLift : Ambient F.phi)
    (hfield : ∀ s : S, SemidirectProduct.inl (phi s : G) =
      fieldLift * SemidirectProduct.inl (s : G) * fieldLift⁻¹)
    (hdiagonal : ∀ s : S, SemidirectProduct.inl (delta s : G) =
      diagonalLift * SemidirectProduct.inl (s : G) * diagonalLift⁻¹)
    {U : Type} [Group U] [Finite U]
    (C0 : UniversalPerfectCentralCover U S) (hScenter : Subgroup.center S = ⊥)
    (chi0 : OrdinaryIrreducibleCharacter U)
    (hcoverTrace : ∀ u : U, chi0.character u = thetaS.character (C0.projection u)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((geo).full J hJ).normal
    ∃ (Xhat : Irr (Ambient F.phi))
      (Q : CyclotomicMatchedPairData (lower F.phi S) (carrier F.phi (C.parabolic b J) 1)
        (thetaS.pullbackOfEquiv (lowerEquiv F.phi S).symm) (conjugationImage (lower F.phi S))),
      (∀ g : G, Xhat (SemidirectProduct.inl g) = chi g) ∧
      Q.alpha = E7A1D6LowerRestrictionR39.lowerCharacter
        (C.parabolic b J) (C.levi J) (C.radical b J) S le_sup_left le_sup_right
        ((geo).full J hJ).disjoint ((geo).full J hJ).product hUS F.phi
        (F.parabolic_map b J) rho hirrS ∧
      Q.alpha.field = characterField (Representation.character
        (rho.comp (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J)))) ∧
      Q.upperDimension = Xhat.realization.degree ∧ Q.lowerDimension = (YP).realization.degree ∧
      HEq Q.upper (hAmbient.realise Xhat.realization).representation ∧
      HEq Q.lower (hHP.realise (YP).realization).representation ∧
      ∃ R : CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer,
        R.pair.alpha.field = Q.alpha.field := by
  letI : Fintype S := Fintype.ofFinite S
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((geo).full J hJ).normal
  obtain ⟨Xhat, Q, hX, hQ, hfieldQ, hdimX, hdimY, hmodelX, hmodelY⟩ :=
    E7A1D6OriginalNonlinearMatchedR54.original_nonlinear_pair
      C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
      F J hJ rho hirr hcusp Xi hext hAmbient hHP S hUS hSP hproper hcentral
      hirrS chi thetaS hchiS hocc hSourceField hchiField
  let spin := lowerEquiv F.phi S
  have htop := E7MixedOriginalFullCoverR50.original_action_top
    spin phi delta hform fieldLift diagonalLift hfield hdiagonal
  have htrace (s : S) :
      (thetaS.pullbackOfEquiv spin.symm).character (spin s) = thetaS.character s := by
    change thetaS.character (spin.symm (spin s)) = thetaS.character s
    rw [spin.symm_apply_apply]
  let R := E7MixedOriginalFullCoverR50.original_full_cover
    spin C0 Q thetaS chi0 htrace hcoverTrace hScenter htop
  have hRF : R.pair.alpha.field = Q.alpha.field :=
    E7MixedOriginalFullCoverR50.original_full_cover_lower_field
      spin C0 Q thetaS chi0 htrace hcoverTrace hScenter htop
  exact ⟨Xhat, Q, hX, hQ, hfieldQ, hdimX, hdimY, hmodelX, hmodelY, R, hRF⟩

end Feit.E7A1D6OriginalNonlinearFullCoverR54
