import Feit.EvenSymplecticC4MatchedR33
import Feit.OrdinaryFieldOriginalConclusionR33

/-! The genuine Harish-Chandra upper and C4 matching for unipotent
characters of the even symplectic group. Original toral or cuspidal-quotient
HC data are retained. The signed root and compatible completion models are
chosen before coefficient places; no upper return or matched pair is an input.
The nonidentity semisimple-series Levi argument is a separate task. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenSymplecticHCOriginalR33
open Representation NumberField IsDedekindDomain CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open OrdinaryFieldOriginalConclusionR33
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open scoped MatrixGroups

variable {S I X Y : Type*} [Group S] [Fintype S] [Fintype I]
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
  {F2 k : Type*} [Field F2] [Fintype F2] [Field k] [Fintype k]
  [Algebra F2 k] [CharP k 2] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (f : ℕ) (hf : 0 < f)
  (A : G2OriginalIsolatedOddR29.FieldRecognition F.phi f)
  (hF2 : Nat.card F2 = 2) (hdegree : Module.finrank F2 k = f)
  (iota : SL(3, k) →* S) (hiota : Function.Injective iota)
  (he : ∀ M, F.phi (iota M) = iota (Matrix.SpecialLinearGroup.map
    (TrialityUnipotentEvenNormR33.sigma (F := F2) (k := k)).toRingHom M))
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hA : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
  (hBH : ∀ H : Subgroup (Ambient F.phi), BrauerRealisationInput H)
  (chi : Irr S) (hchi : chi.field = ⊥) (hinv : ∀ g, chi (F.phi g) = chi g)
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : S → ℂ) ≠ 0)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK4 : K = cyclotomicField 4)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hcompletion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField F.phi K hK hI alpha)
      (coefficientField F.phi K hK hI alpha))
  (UG : Set (Irr S)) (omegaG : UG → ℂ)

include hF2 hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hA hHP hHL hBH
  hf A hdegree hiota he hchi hinv hocc hK4 hlambdaK hcompletion in
/-- The toral unipotent HC branch, with alpha=1 and the literal native C4 line. -/
theorem toral_from_original
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    Nonempty (TrialityUnipotentConclusionR33.Witness F.phi chi hA hBH) := by
  let models := originalModels F.phi K hK hI 1 (hcompletion 1)
  have hchiK : chi.field ≤ K := by rw [hchi]; exact bot_le
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hA) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (f := f) (hf := hf) (horder := A.order) (alpha := (1 : ℂ))
    (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
    (alphaUnit := 1) (halphaUnit := by simp) (hinv := hinv) (models := models)
    hlambda (by simp) hFrobOne
  exact EvenSymplecticC4MatchedR33.exists_matched F.phi f A K hK hK4 1
    (Or.inl rfl) chi hinv iota hiota he hdegree hA hBH Z hZn hreturns

variable
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  (hQL : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier F.phi (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  {H : Type*} [Group H] [Finite H] (pi : C.levi J →* H) (psi : MulAut H)
  (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : Kˣ) (hq : (q0 : K) = (2 : K) ^ f) (a : ℤ)
  (xi : ℂ) (hsign : xi = 1 ∨ xi = -1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) =
    xi * ((q0 : K) : ℂ) ^ a)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input C
    (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
    UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda
local notation "uniformModels" => fun alpha => originalModels F.phi K hK hI alpha
  (hcompletion alpha)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hF2 hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hA hHP hHL hBH
  hNL hQL hf A hdegree hiota he hchi hinv hocc hK4 hlambdaK hcompletion
  hq hsign hfull hFrob in
/-- Non-toral unipotent HC data use the actual cuspidal adjoint quotient.
One signed root is chosen globally before all local coefficient extensions. -/
theorem nontoral_from_original
    (uniformD : ∀ (alpha : cyclotomicClosureˣ) (v : Places F.phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data
        (v.adicCompletion (baseField F.phi K hK hI alpha)) H psi f
        (Units.map (localBaseEmbedding F.phi K hK hI alpha v).toMonoidHom (bK))
        (Units.map (localBaseEmbedding F.phi K hK hI alpha v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK
          (localBaseEmbedding F.phi K hK hI alpha v)))
    (uniformCompare : ∀ (alpha : cyclotomicClosureˣ) (v : Places F.phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (uniformModels alpha v).closure),
      (∀ x : coefficientField F.phi K hK hI alpha, j (IntermediateField.inclusion
        (finiteAmbient F.phi K hK hI alpha).toAmbient.field_le_closure x) =
          (uniformModels alpha v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier F.phi (C.levi J) 1)
        (uniformModels alpha v).closure j) :
    Nonempty (TrialityUnipotentConclusionR33.Witness F.phi chi hA hBH) := by
  have hxi : xi ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨alpha, hchoice, halpha⟩ : ∃ alpha : cyclotomicClosureˣ,
      (alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) ∧
      ((alpha : cyclotomicClosure) : ℂ) ^ f = xi := by
    rcases hsign with hpos | hneg
    · exact ⟨1, Or.inl rfl, by simp [hpos]⟩
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq xi hf
      obtain ⟨alpha, heq⟩ := SameRootCyclotomicLineR29.exists_same_root_unit
        z xi f 2 hf (by decide) hz hxi
      have hp : ((alpha : cyclotomicClosure) : ℂ) ^ f = xi := by rw [heq]; exact hz
      exact ⟨alpha, Or.inr (hp.trans hneg), hp⟩
  let models := uniformModels alpha
  have hchiK : chi.field ≤ K := by rw [hchi]; exact bot_le
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_nontoral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hA) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := A.order) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (a := a) (xi := xi) (alpha := ((alpha : cyclotomicClosure) : ℂ))
    (m := 2) (hm := by decide) (hxi := hxi) (hfull := hfull) (halpha := halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob) (hK := hK) (hI := hI)
    (alphaUnit := alpha) (halphaUnit := rfl) (hinv := hinv) (models := models)
    (uniformD alpha) (uniformCompare alpha)
  exact EvenSymplecticC4MatchedR33.exists_matched F.phi f A K hK hK4 alpha
    hchoice chi hinv iota hiota he hdegree hA hBH Z hZn hreturns

end Feit.EvenSymplecticHCOriginalR33
