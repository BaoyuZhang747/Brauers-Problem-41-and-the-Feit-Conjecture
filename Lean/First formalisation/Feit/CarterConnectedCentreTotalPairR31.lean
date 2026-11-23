import Feit.CarterConnectedCentreFixedPairR28
import Feit.CanonicalCharacterIsotypicInputR31
import Feit.CanonicalIsotypicCharacterSumR31

/-! The original fixed-pair witnesses chosen simultaneously for all occurring
characters, with their literal total induced-character identity. The only new
source predicate is the separately scoped canonical character/component
correspondence. Finiteness, the upper direct sum and its trace sum are derived.
The normal induced representation and the normal restriction of the upper
induced representation are compared by actual induction equivalences. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterConnectedCentreTotalPairR31
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

open CarterConnectedCentreFixedPairR28

set_option Elab.async false

universe u

variable {G : Type u} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "N" => normal F.phi
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "Lhat" => Irr.ofOrdinary
  (CyclicLiftFiniteCyclotomicModelR16.ordinary F.phi (C.levi J) 1 rho Xi hext hirr)
local notation "Yhat" => inflatedCharacter C F J hJ rho hirr Xi hext (geo)
local notation "Alpha" => CarterOriginalNormalSourceCharacterR25.normalCharacter
  C (geo) F J hJ rho hirr
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J)) (Z)
local notation "XiP" => CarterOriginalAmbientCoinductionR25.sourceInflation C (geo) F J hJ Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (HP)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (HP)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : G →* Ambient F.phi)
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)


local notation "Occ" => {chi : Irr G //
  Feit.characterInnerProduct (Representation.character (NormalInd)) (chi : G → ℂ) ≠ 0}

include hext in
private theorem normal_character :
    (Representation.character (NormalInduced)) = (NormalInd).character := by
  have hind := Representation.char_iso
    (FiniteIndexInductionEquiv.equiv (C.parabolic b J) (Z))
  funext g
  have hj := congrFun (Representation.char_iso
    (CarterOriginalAmbientInductionR25.inductionEquiv C (geo) F J hJ rho Xi hext))
      (SemidirectProduct.inl g)
  change LinearMap.trace ℂ _ ((Induced) (SemidirectProduct.inl g)) =
    LinearMap.trace ℂ _ ((NormalInd) g)
  change LinearMap.trace ℂ _ ((Induced) (SemidirectProduct.inl g)) =
    LinearMap.trace ℂ _
      (CarterOriginalFieldOperatorR25.extension C (geo) F J hJ rho Xi hext
        (SemidirectProduct.inl g)) at hj
  rw [CarterOriginalFieldOperatorR25.extension_inl] at hj
  exact hj.trans (congrFun hind g).symm

variable (hcanonical : CanonicalCharacterIsotypicInputR31.Input.{u, u})

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hcanonical hext in
theorem total_pair :
    ∃ (inst : Fintype (Occ)), letI := inst;
    ∃ (Xhat : Occ → Irr (Ambient F.phi))
      (Wchi : Occ → Subrepresentation (Induced)),
      (∀ chi : Occ,
      (∀ g, (Xhat chi) (SemidirectProduct.inl g) = chi.val g) ∧
      (∀ a : Subgroup.zpowers F.phi, ∀ g, chi.val (a.val g) = chi.val g) ∧
      (∀ x : IndSpace,
        x ∈ (Wchi chi).toSubmodule ↔
          (Representation.asModuleEquiv (NormalInduced)).symm x ∈
            isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalInduced))
              (Representation.asModule chi.val.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := (Wchi chi).toSubmodule)
          (Wchi chi).toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi.val : G → ℂ) * (Xhat chi) a) ∧
      (∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field sigma →
        FixesFieldInCyclotomicClosure chi.val.field sigma →
        ∃ a : Subgroup.zpowers F.phi →* ℂˣ,
          (∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
            (a ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h) ∧
          Irr.galoisConjugate hHP sigma (Yhat) =
            (Yhat).twist (a.comp ((proj).comp (Subgroup.subtype (HP)))) ∧
          Irr.galoisConjugate hAmbient sigma (Xhat chi) = (Xhat chi).twist (a.comp (proj)) ∧
          ∀ a' : Subgroup.zpowers F.phi →* ℂˣ,
            (∀ h : HL, (sigma ((Lhat).closureValue h) : ℂ) =
              (a' ((proj) (h : Ambient F.phi)) : ℂ) * (Lhat) h) → a' = a) ∧
      (Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ →
        Subgroup.center G = ⊥ → C.parabolic b J < ⊤ →
        chi.val.field ≤ (sourceCharacter C J rho hirr).field →
        ∃ M : CyclotomicMatchedPairData N HP
            (chi.val.realization.pullbackOfEquiv (normalEquiv F.phi).symm) (conjugationImage N),
          M.alpha = (Alpha) ∧
          (∀ a, (M.upper.character a : ℂ) = (Xhat chi) a) ∧
          (∀ h, (M.lower.character h : ℂ) = (Yhat) h))) ∧
      (∀ a, (Induced).character a =
        ∑ chi : Occ, Feit.characterInnerProduct (NormalInd).character
          (chi.val : G → ℂ) * Xhat chi a) := by
  classical
  obtain ⟨e0, _⟩ := hcanonical G _ (NormalInd)
  letI : IsNoetherian (MonoidAlgebra ℂ G) (NormalInd).asModule :=
    isNoetherian_of_tower ℂ ((NormalInd).asModuleEquiv.isNoetherian_iff.mpr inferInstance)
  letI : Finite (Occ) := Finite.of_injective e0 e0.injective
  letI : Fintype (Occ) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hex := fun chi : Occ =>
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi.val chi.property
  choose Xhat Wchi h using hex
  refine ⟨Xhat, Wchi, h, ?_⟩
  have hn : (Representation.character (NormalInduced)) = (NormalInd).character :=
    normal_character (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (J := J) (hJ := hJ) (rho := rho) (Xi := Xi) (hext := hext)
  obtain ⟨e, he⟩ := hcanonical G _ (NormalInduced)
  let re : Occ ≃ {chi : Irr G //
      Feit.characterInnerProduct (Representation.character (NormalInduced)) (chi : G → ℂ) ≠ 0} :=
    Equiv.subtypeEquivRight (fun chi => by rw [hn])
  have hW (chi : Occ) (x : IndSpace) :
      x ∈ (Wchi chi).toSubmodule ↔
        (Representation.asModuleEquiv (NormalInduced)).symm x ∈ ((re.trans e) chi).val := by
    change x ∈ (Wchi chi).toSubmodule ↔
      (Representation.asModuleEquiv (NormalInduced)).symm x ∈ (e (re chi)).val
    rw [he]
    exact (h chi).2.2.1 x
  have hsum := CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv
    (Induced) (SemidirectProduct.inl : G →* Ambient F.phi) (re.trans e) Wchi hW
  intro a
  calc
    (Induced).character a = ∑ chi : Occ, (Wchi chi).toRepresentation.character a :=
      congrFun hsum a
    _ = _ := Finset.sum_congr rfl (fun chi _ => (h chi).2.2.2.1 a)

end Feit.CarterConnectedCentreTotalPairR31
