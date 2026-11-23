import Feit.E7A1D6SameNonlinearMatchedR54
import Feit.CarterConnectedCentreFixedPairR28

/-! Construct the one upper character from the original fixed-pair theorem,
then retain its SAME prescribed nonlinear parabolic inflation on the smaller
normal subgroup. No upper character, fixed-pair return or matched pair is a
raw input. Actual root/HC/field/actor/cover population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalNonlinearMatchedR54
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
/- The original cited HC inputs select X exactly once; every later
coefficient return uses that X and the original prescribed Xi inflation. -/
theorem original_nonlinear_pair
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
      (rho.comp (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J))))) :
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
      HEq Q.lower (hHP.realise (YP).realization).representation := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((geo).full J hJ).normal
  obtain ⟨Xhat, W, hX, hinvariant, hW, hmultiple, hReturn, hUnusedMatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  have hY : ∀ p : C.parabolic b J, (YP) (lowerHom F.phi (C.parabolic b J) 1 p) =
      rho.character (ParabolicLeviProjectionR13.projection
        (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        ((geo).full J hJ).disjoint ((geo).full J hJ).product p) := by
    intro p
    have he := CarterOriginalAmbientCoinductionR25.sourceInflation_restriction
      C (geo) F J hJ rho Xi hext
    exact congrArg (fun R : Representation ℂ (C.parabolic b J) (Fin d → ℂ) => R.character p) he
  have hbetaField := E7A1D6LowerRestrictionR39.lowerCharacter_field
    (C.parabolic b J) (C.levi J) (C.radical b J) S le_sup_left le_sup_right
    ((geo).full J hJ).disjoint ((geo).full J hJ).product hUS F.phi
    (F.parabolic_map b J) rho hirrS
  obtain ⟨Q, hQ, hfield, hdimX, hdimY, hmodelX, hmodelY⟩ :=
    E7A1D6SameNonlinearMatchedR54.matched_of_same_fixed_characters
      (C.parabolic b J) (C.levi J) (C.radical b J) S le_sup_left le_sup_right
      ((geo).full J hJ).disjoint ((geo).full J hJ).product hUS F.phi
      (F.parabolic_map b J) hSP hproper hcentral rho hirrS chi thetaS hchiS
      Xhat (YP) hX hY hAmbient hHP (sourceCharacter C J rho hirr).field
      (by rw [hbetaField]; exact hSourceField)
      (by rw [hbetaField]; exact hchiField)
      (by
        intro sigma hLambda hChi
        obtain ⟨aE, hLevi, hLower, hUpper, hUnique⟩ := hReturn sigma hLambda hChi
        exact ⟨aE, hUpper, hLower⟩)
  exact ⟨Xhat, Q, hX, hQ, hfield, hdimX, hdimY, hmodelX, hmodelY⟩

end Feit.E7A1D6OriginalNonlinearMatchedR54
