import Feit.EvenDTwistedOriginalCasesR54
import Feit.SplitDOriginalCoverClausesR54

/-! Original split-D HC clauses extend the same-cover partial dispatcher.
Exact raw geometry and published ordinary extension inputs are retained;
the required matched/source result is constructed by the passed parent.
All-character case population and triality integration remain INTERNAL. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDSplitOriginalCasesR55
open CharacterExtensions Representation NumberField IsDedekindDomain
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)
attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

-- Supply the existing intermediate-field scalar instance directly. This
-- only shortens instance search; it introduces no data or hypothesis.
local instance localModelBaseAlgebra {S : Type} [Group S] [Finite S]
    (phi : MulAut S) (alpha : cyclotomicClosureˣ) :
    Algebra (baseField phi (cyclotomicField 4)
      (cyclotomicField_le_closure (by decide : 0 < 4))
      (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alpha)
      (coefficientField phi (cyclotomicField 4)
      (cyclotomicField_le_closure (by decide : 0 < 4))
      (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alpha) :=
  IntermediateField.toAlgebra _

-- Factor only the existing prescribed local comparison proposition through
-- abstract coefficient/base fields, avoiding repeated huge instance synthesis.
private def localComparison
    (Coeff : IntermediateField ℚ ℂ) [NumberField Coeff]
    (Base : IntermediateField ℚ Coeff) [NumberField Base]
    (hCoeff : Coeff ≤ cyclotomicClosure)
    (models : ∀ v : HeightOneSpectrum (𝓞 Base),
      CyclotomicLocalKummer.LocalModel Base Coeff v)
    (T : Type) [Group T] [Finite T] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 Base),
    ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
    ∀ j : cyclotomicClosure →ₐ[ℚ] (models v).closure,
    (∀ vE : Coeff, j (IntermediateField.inclusion hCoeff vE) =
      (models v).coefficientEmbedding vE) →
    CyclotomicVirtualTraceComparisonInputR29.Input T (models v).closure j

inductive RawCase (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) : Prop where
  | previous (D : EvenDTwistedOriginalCasesR54.RawCase simple cover rho0) : RawCase simple cover rho0
  | toral
  {S I X Y : Type}
  [Group S]
  [Fintype S]
  [Fintype I]
  [AddCommGroup X]
  [Module ℚ X]
  [AddCommGroup Y]
  [Module ℚ Y]
  {P : RootPairing I ℚ X Y}
  [P.IsCrystallographic]
  [P.IsReduced]
  {b : P.Base}
  {B : BNSubgroups S}
  (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2)
  (hlevi : StandardLeviSignature C 2)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2)
  (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2)
  (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2)
  (hG2 : AdditiveGeometrySignature C 2)
  {k : Type}
  [Field k]
  [Fintype k]
  {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (J : Finset I)
  (hJ : J ⊆ b.support)
  {d : ℕ}
  (rhoHC : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rhoHC)
  (hcusp : Cuspidal C J rhoHC)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
  (chi : Irr S) (hchi : chi.field = ⊥)
  (hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC)).character (chi : S → ℂ) ≠ 0)
  (hlambdaK : ((sourceCharacter C J rhoHC hirr)).field ≤ (cyclotomicField 4))
  (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (alphaC : ℂ) (alphaUnit : cyclotomicClosureˣ)
  (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alphaC)
  (hinvF : ∀ s, chi (F.phi s) = chi s)
  (models : Models F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit)
  (UG : Set (Irr S)) (omegaG : UG → ℂ)
  [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers F.phi × Gamma →* MulAut S)
  (hfieldAction : ∀ z : Subgroup.zpowers F.phi, rho (z, 1) = (z : MulAut S))
  (A : Subgroup (MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers F.phi × Gamma) ≃* A)
  (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)
  (theta : Irr (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)))
  (htheta : ∀ n : (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)), theta n = chi (E.symm (n : A)).left)
  (X0 : CharacterExtensions (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) theta)
  (hA : BrauerRealisationInput A)
  (hB1 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers F.phi)) (1 : Subgroup.zpowers F.phi →* Gamma)))))) (hB2 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))))))
  (hMiddle : BrauerRealisationInput (S3SemidirectParityR11.middle Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma)))))
  (hinvG : ∀ g : Gamma, ∀ s : S, chi ((rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) g s) = chi s)
  (hloc : ∀ T : Subgroup Gamma, Nat.card T = 2 →
    ∃ W : Irr (S ⋊[S3SemidirectParityR11.restrictedAction Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) T] T),
      W.field = ⊥ ∧ ∀ s : S, W (SemidirectProduct.inl s) = chi s)
  (u x : S) (hu : orderOf u = 4) (hfu : F.phi u = u) (hx : Commute x u)
  (hgu : ∀ g : Gamma, rho (1, g) u = u)
  (hgx : ∀ g : Gamma, rho (1, g) x = x)
    (hlambda : ∀ l : C.levi J, (sourceCharacter C J rhoHC hirr) l = 1)
    (hrootOne : alphaC ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input
      C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC hirr hcusp UG omegaG 1)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ (0 : ℕ)))
    (hfullActor : A = characterStabilizer chi)
    (e : S ≃* cover.Carrier)
    (htrace : ∀ s, chi s = rho0.character (e s)) : RawCase simple cover rho0

  | nontoral
  {S I X Y : Type} [Group S] [Fintype S] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups S} (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2) (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2) (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rhoHC : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rhoHC) (hcusp : Cuspidal C J rhoHC)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  (hQL : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier F.phi (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  (chi : Irr S) (hchi : chi.field = ⊥)
  (hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC)).character (chi : S → ℂ) ≠ 0)
  (hlambdaK : ((sourceCharacter C J rhoHC hirr)).field ≤ (cyclotomicField 4))
  (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (alphaC : ℂ) (alphaUnit : cyclotomicClosureˣ)
  (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alphaC)
  (hinvF : ∀ s, chi (F.phi s) = chi s)
  (models : Models F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit)
  (UG : Set (Irr S)) (omegaG : UG → ℂ)
  [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers F.phi × Gamma →* MulAut S)
  (hfieldAction : ∀ z : Subgroup.zpowers F.phi, rho (z, 1) = (z : MulAut S))
  (A : Subgroup (MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers F.phi × Gamma) ≃* A)
  (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)
  (theta : Irr (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)))
  (htheta : ∀ n : (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)), theta n = chi (E.symm (n : A)).left)
  (X0 : CharacterExtensions (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) theta)
  (hA : BrauerRealisationInput A)
  (hB1 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers F.phi)) (1 : Subgroup.zpowers F.phi →* Gamma)))))) (hB2 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))))))
  (hMiddle : BrauerRealisationInput (S3SemidirectParityR11.middle Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma)))))
  (hinvG : ∀ g : Gamma, ∀ s : S, chi ((rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) g s) = chi s)
  (hloc : ∀ T : Subgroup Gamma, Nat.card T = 2 →
    ∃ W : Irr (S ⋊[S3SemidirectParityR11.restrictedAction Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) T] T),
      W.field = ⊥ ∧ ∀ s : S, W (SemidirectProduct.inl s) = chi s)
  (u x : S) (hu : orderOf u = 4) (hfu : F.phi u = u) (hx : Commute x u)
  (hgu : ∀ g : Gamma, rho (1, g) u = u)
  (hgx : ∀ g : Gamma, rho (1, g) x = x)
  {H : Type} [Group H] [Finite H]
  (pi : C.levi J →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rhoHC hirr) thetaH)
  (bLambda : ((sourceCharacter C J rhoHC hirr)).fieldˣ) (q0 : (cyclotomicField 4)ˣ) (hq : (q0 : (cyclotomicField 4)) = (2 : (cyclotomicField 4)) ^ f)
  (a : ℤ) (xi : ℂ) (hxi : xi ^ 2 = 1)
  (hfull : (((bLambda : ((sourceCharacter C J rhoHC hirr)).field) : ℂ)) = xi * ((q0 : (cyclotomicField 4)) : ℂ) ^ a)
  (halpha : alphaC ^ f = xi)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC hirr hcusp UG omegaG xi)
    (D : ∀ v : Places F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (baseField F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit)) H psi f
        (Units.map ((localBaseEmbedding F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit) v).toMonoidHom ((Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda))) (Units.map ((localBaseEmbedding F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit) v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi ((sourceCharacter C J rhoHC hirr)) thetaH hquot (cyclotomicField 4) hlambdaK ((localBaseEmbedding F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit) v)))
    (hcompare : localComparison (coefficientField F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit) (baseField F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit)
      (finiteAmbient F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit).toAmbient.field_le_closure models (carrier F.phi (C.levi J) 1))
    (n : ℕ) (hxiI : xi = Complex.I ^ n)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ n))
    (hfullActor : A = characterStabilizer chi)
    (e : S ≃* cover.Carrier)
    (htrace : ∀ s, chi s = rho0.character (e s)) : RawCase simple cover rho0

theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple) (rho0 : OrdinaryIrreducibleCharacter cover.Carrier)
    (data : RawCase simple cover rho0)
    (B0 : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent B0)
    (hB0 : B0 ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B0.comap (outerAutomorphismMap cover.Carrier))) := by
  cases data with
  | previous D => exact EvenDTwistedOriginalCasesR54.prescribed_cover_clause simple cover rho0 D B0 hnil hB0
  | toral C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 F J hJ rhoHC hirr hcusp hAmbient hHP hHL chi hchi hocc hlambdaK f hf horder alphaC alphaUnit halphaUnit hinvF models UG omegaG hnonabelian Gamma rho hfieldAction A E hE theta htheta X0 hA hB1 hB2 hMiddle hinvG hloc u x hu hfu hx hgu hgx hlambda hrootOne hFrobOne hword hfullActor e htrace =>
      exact SplitDOriginalCoverClausesR54.toral_prescribed_cover_clause
        (C := C)
        (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected)
        (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
        (hG1 := hG1) (hG2 := hG2)
        (F := F) (J := J) (hJ := hJ)
        (rhoHC := rhoHC) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient)
        (hHP := hHP) (hHL := hHL) (chi := chi) (hchi := hchi)
        (hocc := hocc) (hlambdaK := hlambdaK) (f := f) (hf := hf)
        (horder := horder) (alphaC := alphaC) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit)
        (hinvF := hinvF) (models := models) (UG := UG) (omegaG := omegaG)
        (hnonabelian := hnonabelian) (Gamma := Gamma) (rho := rho) (hfieldAction := hfieldAction)
        (A := A) (E := E) (hE := hE) (theta := theta)
        (htheta := htheta) (X0 := X0) (hA := hA) (hB1 := hB1)
        (hB2 := hB2) (hMiddle := hMiddle) (hinvG := hinvG) (hloc := hloc)
        (u := u) (x := x) (hu := hu) (hfu := hfu)
        (hx := hx) (hgu := hgu) (hgx := hgx) (hlambda := hlambda)
        (hrootOne := hrootOne) (hFrobOne := hFrobOne) (hword := hword)
        (hfullActor := hfullActor) (simple := simple) (cover := cover)
        (rho0 := rho0) (e := e) (htrace := htrace) (B0 := B0) (_hnil := hnil) (hB0 := hB0)

  | nontoral C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 F J hJ rhoHC hirr hcusp hAmbient hHP hHL hNL hQL chi hchi hocc hlambdaK f hf horder alphaC alphaUnit halphaUnit hinvF models UG omegaG hnonabelian Gamma rho hfieldAction A E hE theta htheta X0 hA hB1 hB2 hMiddle hinvG hloc u x hu hfu hx hgu hgx pi psi thetaH hquot bLambda q0 hq a xi hxi hfull halpha hFrob D hcompare n hxiI hword hfullActor e htrace =>
      exact SplitDOriginalCoverClausesR54.nontoral_prescribed_cover_clause
        (C := C)
        (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected)
        (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
        (hG1 := hG1) (hG2 := hG2)
        (F := F) (J := J) (hJ := hJ)
        (rhoHC := rhoHC) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient)
        (hHP := hHP) (hHL := hHL) (chi := chi) (hchi := hchi)
        (hocc := hocc) (hlambdaK := hlambdaK) (f := f) (hf := hf)
        (horder := horder) (alphaC := alphaC) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit)
        (hinvF := hinvF) (models := models) (UG := UG) (omegaG := omegaG)
        (hnonabelian := hnonabelian) (Gamma := Gamma) (rho := rho) (hfieldAction := hfieldAction)
        (A := A) (E := E) (hE := hE) (theta := theta)
        (htheta := htheta) (X0 := X0) (hA := hA) (hB1 := hB1)
        (hB2 := hB2) (hMiddle := hMiddle) (hinvG := hinvG) (hloc := hloc)
        (u := u) (x := x) (hu := hu) (hfu := hfu)
        (hx := hx) (hgu := hgu) (hgx := hgx) (hword := hword)
        (hNL := hNL) (hQL := hQL) (pi := pi)
        (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda)
        (q0 := q0) (hq := hq) (a := a) (xi := xi)
        (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
        (D := D) (hcompare := hcompare) (n := n) (hxiI := hxiI)
        (hfullActor := hfullActor) (simple := simple) (cover := cover)
        (rho0 := rho0) (e := e) (htrace := htrace) (B0 := B0) (_hnil := hnil) (hB0 := hB0)

theorem source_condition (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho : OrdinaryIrreducibleCharacter cover.Carrier, RawCase simple cover rho) :
    CyclotomicSourceConditionOnCover cover.cover := by
  intro rho B hnil hB
  exact prescribed_cover_clause simple cover rho (hcases rho) B hnil hB

theorem has_source (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (hcases : ∀ rho : OrdinaryIrreducibleCharacter cover.Carrier, RawCase simple cover rho) :
    HasCyclotomicSource simple := ⟨cover, source_condition simple cover hcases⟩

end Feit.EvenDSplitOriginalCasesR55
