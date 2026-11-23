import Feit.E7OriginalCyclicLowerR36
import Feit.E7UnipotentPhaseGlobalR36
import Feit.OrdinaryFieldOriginalConclusionR33
import Feit.F4SqrtTwoCyclotomicFieldR29
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Original E7 unipotent HC conclusions at characteristic two and period f.
The actual source character, table phase, full scalar and cohomological family
are retained. One alpha is chosen before the upper and prescribed C24 lower.
The cited 76-character table supplies only original HC/field/scalar inputs. -/
noncomputable section
namespace Feit.E7UnipotentOriginalR36
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 OrdinaryFieldOriginalConclusionR33
open scoped MatrixGroups

private theorem exists_half_power (K : IntermediateField ℚ ℂ)
    (hK : K = cyclotomicField 24) (a : ℤ) :
    ∃ r : K, r ≠ 0 ∧ (r : ℂ) = (((2 : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ∈ K := by
    rw [hK]
    exact cyclotomicField_le_of_dvd (by decide : 8 ∣ 24)
      F4SqrtTwoCyclotomicFieldR29.sqrt_two_mem
  let t : K := ⟨(Real.sqrt 2 : ℂ), hs⟩
  have ht : t ≠ 0 := by
    have htC : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by positivity : 0 < Real.sqrt 2))
    intro h
    exact htC (congrArg (fun x : K => (x : ℂ)) h)
  refine ⟨t ^ a, zpow_ne_zero a ht, ?_⟩
  have he : (Real.sqrt 2) ^ a = (2 : ℝ) ^ ((a : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt (a : ℝ) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_intCast]
  change (Real.sqrt 2 : ℂ) ^ a = _
  rw [← Complex.ofReal_zpow, he]

open CategoryTheory AlgebraicGeometry Representation NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CarterOriginalBaseFactProposalsR14 CarterConstructedOriginalDataR16
open CarterConstructedLongestFactsR15 CarterOffGammaRawReverseR15
open CarterOriginalCharacterExtensionR25 OrdinaryFieldLocalGlobalUpperR32
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
set_option Elab.async false

section Original
variable (F0 L : Type) [Field F0] [Fintype F0] [Field L]
  [Algebra F0 L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F0 L G sigma)
  (f : ℕ) (hf : 0 < f) [Fintype (fixed (pointEnd L sigma) f)]

local notation "S" => fixed (pointEnd L sigma) f
local notation "phi" => automorphism (pointEnd L sigma) f hf

variable (A : G2OriginalIsolatedOddR29.FieldRecognition ((automorphism (pointEnd L sigma) f hf)) f)
  {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups (fixed (pointEnd L sigma) f)} (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2) (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2) (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (hphi : F.phi = (automorphism (pointEnd L sigma) f hf))
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)

local notation "FA" => literalFieldAction C F (phi) hphi

variable
  (hAmbient : BrauerRealisationInput (Ambient ((automorphism (pointEnd L sigma) f hf))))
  (hHP : BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1))
  (chi : Irr (fixed (pointEnd L sigma) f))
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : (fixed (pointEnd L sigma) f) → ℂ) ≠ 0)
variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hKeq : K = cyclotomicField 24)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
variable (alphaUnit : cyclotomicClosureˣ)
  (hinv : ∀ g, chi (((automorphism (pointEnd L sigma) f hf)) g) = chi g)
  (models : Models ((automorphism (pointEnd L sigma) f hf)) K hK hI alphaUnit)
variable (hBH : ∀ H : Subgroup (Ambient ((automorphism (pointEnd L sigma) f hf))), BrauerRealisationInput H)
variable (embedding : SL(2, ZMod 2) × SL(6, ZMod 2) →* fixed (pointEnd L sigma) 1)
  (hembedding : Function.Injective embedding)
variable (UG : Set (Irr (fixed (pointEnd L sigma) f))) (omegaG : UG → ℂ)

include F hphi hAmbient A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hocc hlambdaK hchiK hKeq hinv hBH hembedding in
/-- The original toral HC series has the manuscript's matched relation,
including the cyclic order-twenty-four intersection and its prescribed faithful K24 line.
The upper return, lower geometry and literal C24 line are all deductions. -/
theorem toral_original_conclusion
    (models : Models (phi) K hK hI alphaUnit)
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (halpha : (((alphaUnit : cyclotomicClosure) : ℂ)) ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    E7OriginalCyclicLowerR36.Conclusion (pointEnd L sigma) f hf chi := by
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) f A]
    exact A.equivalence.injective
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := FA) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (f := f) (hf := hf) (horder := A.order)
    (alpha := ((alphaUnit : cyclotomicClosure) : ℂ))
    (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
    (alphaUnit := alphaUnit) (halphaUnit := rfl) (hinv := hinv) (models := models)
    hlambda halpha hFrobOne
  apply E7OriginalCyclicLowerR36.exists_original_lower_matched
    F0 L G sigma hLang hDomain f hf A.order hfaith embedding hembedding 0
    alphaUnit (by simpa [E7CyclicTwentyFourLineR36.phase] using halpha) chi Z hZn hAmbient hBH
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by simpa only [hKeq] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

variable
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower ((automorphism (pointEnd L sigma) f hf)) (C.levi J)) (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1)))
  (hQL : letI := lowerNormal ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1 (((literalFieldAction C F (automorphism (pointEnd L sigma) f hf) hphi)).levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower ((automorphism (pointEnd L sigma) f hf)) (C.levi J)) (carrier ((automorphism (pointEnd L sigma) f hf)) (C.levi J) 1)))
  {H0 : Type*} [Group H0] [Finite H0] (pi : C.levi J →* H0) (psi : MulAut H0)
  (thetaH : Irr H0)
  (hquot : OriginalAdjointQuotientInputR29.Input ((automorphism (pointEnd L sigma) f hf)) (C.levi J) (((literalFieldAction C F (automorphism (pointEnd L sigma) f hf) hphi)).levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : Kˣ) (hq : (q0 : K) = (2 : K) ^ f) (a : ℤ)
  (xi : ℂ) (i : Fin 6) (hxi : xi = E7CyclicTwentyFourLineR36.phase i)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) =
    xi * (((2 : ℝ) ^ ((a : ℝ) / 2) : ℝ) : ℂ) ^ f)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
    UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda
local notation "Coeff" => coefficientField (phi) K hK hI alphaUnit
local notation "Base" => baseField (phi) K hK hI alphaUnit
local notation "iK" => OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
  (phi) K hK hI alphaUnit

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hAmbient A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hNL hQL hocc hlambdaK hchiK hKeq hinv hBH hembedding
  hq hxi hfull hFrob in
/-- The non-toral original HC series has the same manuscript conclusion.
The full signed Frobenius family is used over the actual K-completions;
its local and global returns are constructed using the same alpha. -/
theorem nontoral_original_conclusion
    (halpha : (((alphaUnit : cyclotomicClosure) : ℂ)) ^ f = xi)
    (D : ∀ v : Places (phi) K hK hI alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) H0 psi f
        (Units.map (iK v).toMonoidHom (bK)) (Units.map (iK v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues (phi) (C.levi J) ((FA).levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : Coeff, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alphaUnit).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier (phi) (C.levi J) 1)
        (models v).closure j) :
    E7OriginalCyclicLowerR36.Conclusion (pointEnd L sigma) f hf chi := by
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) f A]
    exact A.equivalence.injective
  obtain ⟨r, hr, hrOriginal⟩ := exists_half_power K hKeq a
  have hxi24 : xi ^ 24 = 1 := by rw [hxi]; exact E7CyclicTwentyFourLineR36.phase_pow i
  have hfullR : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) =
      xi * (r : ℂ) ^ f := by simpa only [hrOriginal] using hfull
  obtain ⟨Z, hZn, hreturns⟩ := E7UnipotentPhaseGlobalR36.exists_phase_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := FA) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := A.order) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (r := r) (hr := hr) (a := a) (hrOriginal := hrOriginal)
    (xi := xi) (alpha := ((alphaUnit : cyclotomicClosure) : ℂ))
    (hxi := hxi24) (hfull := hfullR) (halpha := halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob) (hK := hK) (hI := hI)
    (alphaUnit := alphaUnit) (halphaUnit := rfl) (hinv := hinv) (models := models) D hcompare
  apply E7OriginalCyclicLowerR36.exists_original_lower_matched
    F0 L G sigma hLang hDomain f hf A.order hfaith embedding hembedding i
    alphaUnit (halpha.trans hxi) chi Z hZn hAmbient hBH
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by simpa only [hKeq] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

variable (hcompletion : ∀ alpha : cyclotomicClosureˣ,
  FinitePlaceGalois.CompletionInput (baseField ((automorphism (pointEnd L sigma) f hf)) K hK hI alpha)
    (coefficientField ((automorphism (pointEnd L sigma) f hf)) K hK hI alpha))
local notation "uniformModels" => fun alpha => originalModels (phi) K hK hI alpha
  (hcompletion alpha)

include F hphi hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hocc hlambdaK hchiK hKeq hinv hBH hembedding in
/-- In the toral branch the normalization root is chosen natively as one. -/
theorem toral_original_from_uniform
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    E7OriginalCyclicLowerR36.Conclusion (pointEnd L sigma) f hf chi := by
  exact toral_original_conclusion
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hphi := hphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc)
    (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK) (hK := hK) (hI := hI)
    (hinv := hinv) (hBH := hBH) (embedding := embedding) (hembedding := hembedding) (UG := UG) (omegaG := omegaG)
    (alphaUnit := 1) (models := uniformModels 1) hlambda (by simp) hFrobOne

include hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hNL hQL hocc hlambdaK hchiK hKeq hinv hBH hembedding
  hq hxi hfull hFrob in
/-- Original cohomological data vary only by coefficient extension. Choose
one alpha after the fixed original xi, then derive both upper and lower data. -/
theorem nontoral_original_from_uniform
    (uniformD : ∀ (alpha : cyclotomicClosureˣ) (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data
        (v.adicCompletion (baseField (phi) K hK hI alpha)) H0 psi f
        (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
          (phi) K hK hI alpha v).toMonoidHom (bK))
        (Units.map (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding
          (phi) K hK hI alpha v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues (phi) (C.levi J) ((FA).levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK
          (OrdinaryFieldOriginalBaseExplicitR33.localBaseEmbedding (phi) K hK hI alpha v)))
    (uniformCompare : ∀ (alpha : cyclotomicClosureˣ) (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (uniformModels alpha v).closure),
      (∀ x : coefficientField (phi) K hK hI alpha, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alpha).toAmbient.field_le_closure x) =
          (uniformModels alpha v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier (phi) (C.levi J) 1)
        (uniformModels alpha v).closure j) :
    E7OriginalCyclicLowerR36.Conclusion (pointEnd L sigma) f hf chi := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq xi hf
  obtain ⟨alpha, he⟩ := SameRootCyclotomicLineR29.exists_same_root_unit z xi f 24
    hf (by decide) hz (by rw [hxi]; exact E7CyclicTwentyFourLineR36.phase_pow i)
  have halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = xi := by rw [he]; exact hz
  exact nontoral_original_conclusion
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hphi := hphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc)
    (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK) (hK := hK) (hI := hI)
    (hinv := hinv) (hBH := hBH) (embedding := embedding) (hembedding := hembedding) (UG := UG) (omegaG := omegaG)
    (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (bLambda := bLambda) (q0 := q0) (hq := hq) (a := a) (xi := xi) (i := i) (hxi := hxi)
    (hfull := hfull) (hFrob := hFrob) (alphaUnit := alpha) (models := uniformModels alpha)
    halpha (uniformD alpha) (uniformCompare alpha)

end Original
end Feit.E7UnipotentOriginalR36
