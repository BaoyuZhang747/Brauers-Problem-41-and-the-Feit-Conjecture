import Feit.E7A1D6PrincipalTorusMatchedR54
import Feit.E7A1D6NaturalActorR54

/-! Original principal A1D6 full actor from the same literal lifts.
The natural equivalence is derived before the single upper/Tdelta construction;
its returned upper then identifies the prescribed normal character's full
stabilizer. Actual raw geometry and all74/all84 population remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalOriginalFullActorR54
open Representation
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (theta : C.levi J →* ℚˣ)
  (hcusp : Cuspidal C J (linearCharacterRepresentation (complexLine theta)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)



include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP in
/- No actor equivalence, image equality or matched conclusion is an input. -/
theorem exists_original_principal_full_actor
    (hinv : ∀ l, theta (lowerAction F.phi (C.levi J) 1 (F.levi_map J)
      (Subgroup.one_mem _) l) = theta l)
    (chi : Irr G) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ (linearCharacterRepresentation (complexLine theta)))).character
      (chi : G → ℂ) ≠ 0)
    (S Tdelta : Subgroup G)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers F.phi).subtype S).Normal]
    (hTdelta : ∀ a : Subgroup.zpowers F.phi, ∀ t, t ∈ Tdelta → a.val t ∈ Tdelta)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ t ∈ Tdelta, s * t = g)
    (hproper : S ⊓ Tdelta < S)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hchiS : ∀ s : S, chi (s : G) = rhoS.character s)
    (hcentral : Subgroup.centralizer
      ((E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers F.phi).subtype S) :
        Set (Ambient F.phi)) = ⊥)
    (phi delta : MulAut S)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (fieldLift diagonalLift : Ambient F.phi)
    (hfield : ∀ s : S, SemidirectProduct.inl (phi s : G) =
      fieldLift * SemidirectProduct.inl (s : G) * fieldLift⁻¹)
    (hdiagonal : ∀ s : S, SemidirectProduct.inl (delta s : G) =
      diagonalLift * SemidirectProduct.inl (s : G) * diagonalLift⁻¹)
    (hAA : BrauerRealisationInput (⊤ : Subgroup (MulAut S)))
    (hSub : ∀ U : Subgroup (Ambient F.phi), BrauerRealisationInput U)
    (hASub : ∀ U : Subgroup (⊤ : Subgroup (MulAut S)), BrauerRealisationInput U) :
    ∃ Xhat : Irr (Ambient F.phi),
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      Xhat.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer,
        Q.pair.alpha.field = ⊥ ∧ Q.pair.alpha.degree = 1 := by
  letI : Fintype S := Fintype.ofFinite S
  let K := E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers F.phi).subtype S
  let spin := E6LiteralNormalRestrictionR44.normalEquiv (Subgroup.zpowers F.phi).subtype S
  obtain ⟨e, he, hK, hnormal, hinner⟩ := E7A1D6NaturalActorR54.exists_natural_actor
    K spin hcentral phi delta hform fieldLift diagonalLift hfield hdiagonal
  obtain ⟨Xhat, hX, hXF, Q, hQfield, hQdegree⟩ :=
    E7A1D6PrincipalTorusMatchedR54.exists_principal_torus_matched
      C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
      F J hJ theta hcusp hAmbient hHP hinv chi hchi hocc S Tdelta
      hTdelta hcover hproper rhoS hchiS (⊤ : Subgroup (MulAut S))
      (fun s => Subgroup.mem_top (MulAut.conj s)) e hK S.subtype hinner
      rhoS hchiS hAA hSub hASub
  have hXS (s : S) : Xhat.realization.character (spin s : Ambient F.phi) =
      rhoS.character s := by
    rw [Irr.realization_character]
    exact (hX (s : G)).trans (hchiS s)
  have hfull := E7A1D6NaturalActorR54.same_upper_full_stabilizer
    K spin phi delta hform fieldLift diagonalLift hfield hdiagonal
    rhoS Xhat.realization hXS
  let Qfull : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer :=
    { Q with action_image := Q.action_image.trans hfull }
  exact ⟨Xhat, hX, hXF, Qfull, hQfield, hQdegree⟩

end Feit.E7A1D6PrincipalOriginalFullActorR54
