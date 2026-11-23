import Feit.OrdinaryFieldOriginalConclusionR33

/-! The original odd-orthogonal HC upper on D=SO, with its original
unipotent rhoD. One signed root is chosen before all coefficient places.
The output retains the same quotient character, trivial on D, for matching
with the separate torus-extended lower. No simplicity or full-automorphism
recognition of D is assumed. Original source dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddOrthogonalHCUpperR34
open Representation NumberField IsDedekindDomain CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open OrdinaryFieldOriginalConclusionR33
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

variable {D I X Y : Type*} [Group D] [Fintype D] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups D} (C : RootCoordinates P b B)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hA : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
  (rhoD : Irr D) (hchi : rhoD.field = ⊥) (hinv : ∀ g, rhoD (F.phi g) = rhoD g)
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (rhoD : D → ℂ) ≠ 0)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hcompletion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField F.phi K hK hI alpha)
      (coefficientField F.phi K hK hI alpha))
  (UG : Set (Irr D)) (omegaG : UG → ℂ)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hA hHP hHL
  hf horder hchi hinv hocc hlambdaK hcompletion in
/-- The actual toral HC source yields one upper with alpha=1. -/
theorem toral_from_original
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ alpha : cyclotomicClosureˣ,
      (alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) ∧
      ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = rhoD g) ∧
        ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
          ∃ ell : Ambient F.phi ⧸ normal F.phi →* ℂˣ,
            Irr.galoisConjugate hA tau.val Z =
              Z.twist (ell.comp (QuotientGroup.mk' (normal F.phi))) ∧
            ell (generator F.phi) = CyclotomicKummerCocycle.complexRatio alpha tau.val := by
  let models := originalModels F.phi K hK hI 1 (hcompletion 1)
  have hchiK : rhoD.field ≤ K := by rw [hchi]; exact bot_le
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hA) (hHP := hHP) (hHL := hHL)
    (chi := rhoD) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (f := f) (hf := hf) (horder := horder) (alpha := (1 : ℂ))
    (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
    (alphaUnit := 1) (halphaUnit := by simp) (hinv := hinv) (models := models)
    hlambda (by simp) hFrobOne
  refine ⟨1, Or.inl rfl, Z, hZn, ?_⟩
  intro tau
  obtain ⟨ell, heq, hvalue⟩ := hreturns tau
  refine ⟨ell, heq, ?_⟩
  apply Units.ext
  rw [hvalue]
  unfold CyclotomicKummerCocycle.complexRatio CyclotomicKummerCocycle.ratio
  simp only [Units.coe_map, Units.val_div_eq_div_val]
  rfl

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
  (q0 : Kˣ) (hq : (q0 : K) = (p : K) ^ f) (a : ℤ)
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

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hA hHP hHL
  hNL hQL hf horder hchi hinv hocc hlambdaK hcompletion hq hsign hfull hFrob in
/-- The original cuspidal quotient yields one signed root and its global upper. -/
theorem nontoral_from_original
    (uniformD : ∀ (alpha : cyclotomicClosureˣ) (v : Places F.phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data
        (v.adicCompletion (baseField F.phi K hK hI alpha)) H psi f
        (Units.map (localBaseEmbedding F.phi K hK hI alpha v).toMonoidHom (bK))
        (Units.map (localBaseEmbedding F.phi K hK hI alpha v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK
          (localBaseEmbedding F.phi K hK hI alpha v)))
    (uniformCompare : ∀ (alpha : cyclotomicClosureˣ) (v : Places F.phi K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (uniformModels alpha v).closure),
      (∀ x : coefficientField F.phi K hK hI alpha, j (IntermediateField.inclusion
        (finiteAmbient F.phi K hK hI alpha).toAmbient.field_le_closure x) =
          (uniformModels alpha v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier F.phi (C.levi J) 1)
        (uniformModels alpha v).closure j) :
    ∃ alpha : cyclotomicClosureˣ,
      (alpha = 1 ∨ ((alpha : cyclotomicClosure) : ℂ) ^ f = -1) ∧
      ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = rhoD g) ∧
        ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
          ∃ ell : Ambient F.phi ⧸ normal F.phi →* ℂˣ,
            Irr.galoisConjugate hA tau.val Z =
              Z.twist (ell.comp (QuotientGroup.mk' (normal F.phi))) ∧
            ell (generator F.phi) = CyclotomicKummerCocycle.complexRatio alpha tau.val := by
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
  have hchiK : rhoD.field ≤ K := by rw [hchi]; exact bot_le
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_nontoral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hA) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := rhoD) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := horder) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (a := a) (xi := xi) (alpha := ((alpha : cyclotomicClosure) : ℂ))
    (m := 2) (hm := by decide) (hxi := hxi) (hfull := hfull) (halpha := halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob) (hK := hK) (hI := hI)
    (alphaUnit := alpha) (halphaUnit := rfl) (hinv := hinv) (models := models)
    (uniformD alpha) (uniformCompare alpha)
  refine ⟨alpha, hchoice, Z, hZn, ?_⟩
  intro tau
  obtain ⟨ell, heq, hvalue⟩ := hreturns tau
  refine ⟨ell, heq, ?_⟩
  apply Units.ext
  rw [hvalue]
  unfold CyclotomicKummerCocycle.complexRatio CyclotomicKummerCocycle.ratio
  simp only [Units.coe_map, Units.val_div_eq_div_val]
  rfl

end Feit.OddOrthogonalHCUpperR34
