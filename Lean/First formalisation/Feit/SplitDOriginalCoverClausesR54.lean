import Feit.SplitDOriginalHCCallersR38
import Feit.ConjugationImageTransport
import Feit.TypeASourceTransportR43
import Feit.ChiefFactorSource

/-! Apply the original split-D toral and nontoral HC constructions to the
same prescribed cover. The normal-kernel coordinates and whole action image
are derived from the original semidirect embedding. Raw HC, local extension,
norm and classification dictionaries remain original application inputs;
no selected matched pair is an input to either public clause. Type0 only. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalCoverClausesR54
open CyclicAutomorphismAmbient

private def normalEquiv {S G : Type} [Group S] [Group G]
    (rho : G →* MulAut S) (A : Subgroup (MulAut S))
    (E : S ⋊[rho] G ≃* A) :
    (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) ≃* S where
  toFun n := (E.symm n.val).left
  invFun s := ⟨E (SemidirectProduct.inl s), by
    change (E.symm (E (SemidirectProduct.inl s))).right = 1
    rw [E.symm_apply_apply]
    rfl⟩
  left_inv n := by
    apply Subtype.ext
    apply E.symm.injective
    rw [E.symm_apply_apply]
    exact SemidirectProduct.ext rfl n.property.symm
  right_inv s := by
    change (E.symm (E (SemidirectProduct.inl s))).left = s
    rw [E.symm_apply_apply]
    rfl
  map_mul' n m := by
    change (E.symm (n.val * m.val)).left = _
    rw [map_mul]
    change (E.symm n.val).left * rho (E.symm n.val).right (E.symm m.val).left = _
    have hn : (E.symm n.val).right = 1 := n.property
    rw [hn, map_one, MulAut.one_apply]

private theorem normalEquiv_value {S G : Type} [Group S] [Group G]
    (rho : G →* MulAut S) (A : Subgroup (MulAut S))
    (E : S ⋊[rho] G ≃* A)
    (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)
    (n : MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) :
    MulAut.conj (normalEquiv rho A E n) = ((n : A) : MulAut S) := by
  have hn : E (SemidirectProduct.inl (normalEquiv rho A E n)) = (n : A) :=
    congrArg Subtype.val ((normalEquiv rho A E).symm_apply_apply n)
  exact (hE _).symm.trans (congrArg (fun a : A => (a : MulAut S)) hn)

private theorem original_action_image {S G : Type} [Group S] [Group G]
    [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
    (rho : G →* MulAut S) (A : Subgroup (MulAut S))
    (E : S ⋊[rho] G ≃* A)
    (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s) :
    (conjugationImage (MonoidHom.ker
      (SemidirectProduct.rightHom.comp E.symm.toMonoidHom))).map
      (MulAut.congr (normalEquiv rho A E)).toMonoidHom = A := by
  let N := MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)
  apply conjugationImage_map_congr_of_surjective N (normalEquiv rho A E) A
    (MonoidHom.id A) (fun a => ⟨a,rfl⟩)
  intro a n
  apply (TitsAutomorphismGeometryR37.center_and_inner_centralizer S hnonabelian).2.1
  calc
    MulAut.conj (normalEquiv rho A E (conjugationAction N a n)) =
        (a : MulAut S) * ((n : A) : MulAut S) * (a : MulAut S)⁻¹ :=
      normalEquiv_value rho A E hE _
    _ = (a : MulAut S) * MulAut.conj (normalEquiv rho A E n) * (a : MulAut S)⁻¹ := by
      rw [normalEquiv_value rho A E hE]
    _ = MulAut.conj ((a : MulAut S) (normalEquiv rho A E n)) := by
      ext x
      simp [MulAut.conj_apply, map_mul, map_inv]

private theorem restrict_original_to_cover
    {S G : Type} [Group S] [Group G] [IsSimpleGroup S]
    (hnonabelian : ¬ IsMulCommutative S) (chi : Irr S)
    (rho : G →* MulAut S) (A : Subgroup (MulAut S)) [Finite A]
    (E : S ⋊[rho] G ≃* A)
    (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)
    (theta : Irr (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)))
    (htheta : ∀ n : MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom),
      theta n = chi (E.symm (n : A)).left)
    (hfull : A = characterStabilizer chi)
    (H : Subgroup A)
    (P : CyclotomicMatchedPairData
      (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) H
      theta.realization
      (conjugationImage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom))))
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ s, chi s = rho0.character (e s))
    (B0 : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hB0 : B0 ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B0.comap (outerAutomorphismMap cover.Carrier))) := by
  let eN := normalEquiv rho A E
  have ht : ∀ n, theta.realization.character n = rho0.character ((eN.trans e) n) := by
    intro n
    rw [Irr.realization_character, htheta, htrace]
    rfl
  have hs : characterStabilizer chi = chi.realization.automorphismStabilizer := by
    ext a
    change (∀ s, chi (a s) = chi s) ↔
      (∀ s, chi.realization.character (a s) = chi.realization.character s)
    rw [Irr.realization_character]
  have he : (MulAut.congr (eN.trans e)).toMonoidHom =
      (MulAut.congr e).toMonoidHom.comp (MulAut.congr eN).toMonoidHom := by
    ext a s
    rfl
  have ha : (conjugationImage (MonoidHom.ker
      (SemidirectProduct.rightHom.comp E.symm.toMonoidHom))).map
      (MulAut.congr (eN.trans e)).toMonoidHom = rho0.automorphismStabilizer := by
    rw [he, ← Subgroup.map_map, original_action_image hnonabelian rho A E hE, hfull, hs]
    exact TypeASourceTransportR43.stabilizer_map_of_trace rho0 e
      (by simpa only [Irr.realization_character] using htrace)
  let P0 := P.realizationOfUpperTrace rho0 rho0.automorphismStabilizer (eN.trans e)
    (fun n => (P.upper_affords n).trans (ht n)) ha
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (B0.comap (outerAutomorphismMap cover.Carrier))
    ((rho0.outer_subgroup_le_stabilizer_image_iff B0).mp hB0)
    (TypeASourceTransportR43.inner_mem_outer_preimage B0)⟩

open CharacterExtensions
open Representation NumberField IsDedekindDomain
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {S I X Y : Type} [Group S] [Fintype S] [Fintype I]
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

local notation "K4" => cyclotomicField 4
local notation "hK4" => cyclotomicField_le_closure (by decide : 0 < 4)
local notation "hI4" =>
  mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "lambda" => sourceCharacter C J rhoHC hirr
local notation "HL" => carrier F.phi (C.levi J) 1

variable (chi : Irr S) (hchi : chi.field = ⊥)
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

variable [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers F.phi × Gamma →* MulAut S)
  (hfieldAction : ∀ z : Subgroup.zpowers F.phi, rho (z, 1) = (z : MulAut S))
  (A : Subgroup (MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers F.phi × Gamma) ≃* A)
  (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)

local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i1" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers F.phi)) (1 : Subgroup.zpowers F.phi →* Gamma))
local notation "G" => MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma)
local notation "rhoG" => rho.comp G
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0)) G
local notation "E1" => MonoidHom.range i1
local notation "E2" => MonoidHom.range i2
local notation "B1" => quotientPreimage N E1
local notation "B2" => quotientPreimage N E2

variable (theta : Irr (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)))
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

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP hHL
  hocc hlambdaK hchi hf horder halphaUnit hinvF models hnonabelian hfieldAction hE
  htheta X0 hA hB1 hB2 hMiddle hinvG hloc hu hfu hx hgu hgx in
theorem toral_prescribed_cover_clause
    (hlambda : ∀ l : C.levi J, lambda l = 1)
    (hrootOne : alphaC ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input
      C geo J hJ rhoHC hirr hcusp UG omegaG 1)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ (0 : ℕ)))
    (hfullActor : A = characterStabilizer chi)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ s, chi s = rho0.character (e s))
    (B0 : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B0)
    (hB0 : B0 ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B0.comap (outerAutomorphismMap cover.Carrier))) := by
  classical
  obtain ⟨ell, Y0, P0, hP0⟩ := SplitDOriginalHCCallersR38.matched_from_toral_source
    (S := S) (I := I) (X := X) (Y := Y)
    (P := P) (b := b) (B := B) (C := C)
    (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (k := k) (pin := pin)
    (F := F) (J := J) (hJ := hJ) (d := d)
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
  exact restrict_original_to_cover hnonabelian chi rho A E hE theta htheta hfullActor
    _ P0 simple cover rho0 e htrace B0 hB0


variable {H : Type} [Group H] [Finite H]
  (pi : C.levi J →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rhoHC hirr) thetaH)
  (bLambda : ((sourceCharacter C J rhoHC hirr)).fieldˣ) (q0 : (cyclotomicField 4)ˣ) (hq : (q0 : (cyclotomicField 4)) = (2 : (cyclotomicField 4)) ^ f)
  (a : ℤ) (xi : ℂ) (hxi : xi ^ 2 = 1)
  (hfull : (((bLambda : ((sourceCharacter C J rhoHC hirr)).field) : ℂ)) = xi * ((q0 : (cyclotomicField 4)) : ℂ) ^ a)
  (halpha : alphaC ^ f = xi)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC hirr hcusp UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda
local notation "Coeff" => coefficientField F.phi K4 hK4 hI4 alphaUnit
local notation "Base" => baseField F.phi K4 hK4 hI4 alphaUnit
local notation "baseMap" => localBaseEmbedding F.phi K4 hK4 hI4 alphaUnit

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP hHL hNL hQL hq hxi hfull halpha hFrob
  hocc hlambdaK hchi hf horder halphaUnit hinvF models hnonabelian hfieldAction hE
  htheta X0 hA hB1 hB2 hMiddle hinvG hloc hu hfu hx hgu hgx in
theorem nontoral_prescribed_cover_clause
    (D : ∀ v : Places F.phi K4 hK4 hI4 alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) H psi f
        (Units.map (baseMap v).toMonoidHom (bK)) (Units.map (baseMap v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi (lambda) thetaH hquot K4 hlambdaK (baseMap v)))
    (hcompare : ∀ (v : Places F.phi K4 hK4 hI4 alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ vE : Coeff, j (IntermediateField.inclusion
        (finiteAmbient F.phi K4 hK4 hI4 alphaUnit).toAmbient.field_le_closure vE) =
          (models v).coefficientEmbedding vE) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j)
    (n : ℕ) (hxiI : xi = Complex.I ^ n)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ n))
    (hfullActor : A = characterStabilizer chi)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) (e : S ≃* cover.Carrier)
    (htrace : ∀ s, chi s = rho0.character (e s))
    (B0 : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B0)
    (hB0 : B0 ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B0.comap (outerAutomorphismMap cover.Carrier))) := by
  classical
  obtain ⟨ell, Y0, P0, hP0⟩ := SplitDOriginalHCCallersR38.matched_from_nontoral_source
    (S := S) (I := I) (X := X) (Y := Y)
    (P := P) (b := b) (B := B) (C := C)
    (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal)
    (hG1 := hG1) (hG2 := hG2) (k := k) (pin := pin)
    (F := F) (J := J) (hJ := hJ) (d := d)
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
    (hNL := hNL) (hQL := hQL) (H := H) (pi := pi)
    (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda)
    (q0 := q0) (hq := hq) (a := a) (xi := xi)
    (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
    (D := D) (hcompare := hcompare) (n := n) (hxiI := hxiI)
  exact restrict_original_to_cover hnonabelian chi rho A E hE theta htheta hfullActor
    _ P0 simple cover rho0 e htrace B0 hB0


end Feit.SplitDOriginalCoverClausesR54
