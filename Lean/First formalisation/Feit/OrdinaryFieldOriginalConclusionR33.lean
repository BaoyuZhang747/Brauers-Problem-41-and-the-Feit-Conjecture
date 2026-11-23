import Feit.OrdinaryFieldOriginalLowerR33
import Feit.FieldPrimeCyclicTwelveSubsystemR32
import Feit.G2OriginalIsolatedOddR29
import Feit.OrdinaryFieldCarterGlobalR33
import Feit.SameRootCyclotomicLineR29

/-! Original ordinary-field conclusion. The original prime-field subsystem
maps are cited inputs; an element of order twelve is constructed below.
The actual point-group field automorphism is kept literally throughout the
root-coordinate, Carter and Lang constructions. This file remains a draft
while the original toral/non-toral Carter global parent is being finalised. -/
noncomputable section
namespace Feit.OrdinaryFieldOriginalConclusionR33
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 FieldPrimeCyclicTwelveSubsystemR32
open scoped MatrixGroups

section Subsystem
variable {X : Type*} [Group X] (s : X →* X)
  (Fp E : Type*) [Field Fp] [Finite Fp] [Field E] [Algebra Fp E]
  (p : ℕ) [hChar : CharP E p] (hquad : Module.finrank Fp E = 2)

/-- The four literal source domains of the manuscript's prime-field argument.
No desired-order element or lower character is supplied. -/
def PrimeSubsystemInput : Prop :=
  ((2 : Fp) ≠ 0 ∧ ∃ e1 e2 : SL(2, Fp) →* fixed s 1,
    Function.Injective e1 ∧ Function.Injective e2 ∧
      ∀ x y, Commute (e1 x) (e2 y)) ∨
  (p % 3 = 1 ∧ (2 : Fp) ≠ 0 ∧ ∃ e : SL(3, Fp) →* fixed s 1,
    Function.Injective e) ∨
  (p % 3 = 2 ∧ (2 : E) ≠ 0 ∧ ∃ e :
    unitarySL (QuadraticFiniteFieldTraceOneR2.sigma Fp E hquad).toRingEquiv 1 →*
      fixed s 1, Function.Injective e) ∨
  (p = 2 ∧ ∃ e :
    unitarySL (QuadraticFiniteFieldTraceOneR2.sigma Fp E hquad).toRingEquiv
      (antiGramUnit : (Matrix (Fin 3) (Fin 3) E)ˣ) →* fixed s 1,
    Function.Injective e)

include hChar in
theorem prime_subsystem_order_twelve (hcard : Nat.card Fp = p)
    (h : PrimeSubsystemInput s Fp E p hquad) :
    ∃ z : fixed s 1, orderOf z = 12 := by
  rcases h with ⟨hodd, e1, e2, he1, he2, hcomm⟩ |
    ⟨hmod, hodd, e, he⟩ | ⟨hmod, hodd, e, he⟩ | ⟨hp, e, he⟩
  · exact OrdinaryFieldOriginalLowerR33.f4_prime_order_twelve s hodd e1 e2 he1 he2 hcomm
  · exact injective_subsystem_order_twelve e he
      (exists_order_twelve_sl3 p hcard hmod hodd)
  · exact injective_subsystem_order_twelve e he
      (exists_order_twelve_unitary_odd Fp E hquad p hcard hmod hodd)
  · rcases hp with rfl
    exact injective_subsystem_order_twelve e he
      (exists_order_twelve_unitary_two Fp E hquad hcard)

end Subsystem

section LiteralAction
variable {T I X Y : Type*} [Group T] [Fintype T] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups T} (C : RootCoordinates P b B)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}

/-- Re-express the already identified original root action with the literal
point-group automorphism in its field, so downstream source data use one phi. -/
def literalFieldAction (F : FieldAction C pin) (phi : MulAut T)
    (hphi : F.phi = phi) : FieldAction C pin where
  sigma := F.sigma
  phi := phi
  fixes_torus := by simpa only [← hphi] using F.fixes_torus
  on_root_parameters a t := by simpa only [← hphi] using F.on_root_parameters a t
  fixes_representatives w := by simpa only [← hphi] using F.fixes_representatives w

end LiteralAction

/-- The already cited completion input selects only compatible local fields
and embeddings; no character witness or return is selected. -/
def originalModels {T : Type*} [Group T] [Finite T] (phi : MulAut T)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K) (alpha : cyclotomicClosureˣ)
    (hcompletion : FinitePlaceGalois.CompletionInput
      (OrdinaryFieldLocalGlobalUpperR32.baseField phi K hK hI alpha)
      (OrdinaryFieldLocalGlobalUpperR32.coefficientField phi K hK hI alpha)) :
    OrdinaryFieldLocalGlobalUpperR32.Models phi K hK hI alpha := by
  letI : IsGalois ℚ (OrdinaryFieldLocalGlobalUpperR32.coefficientField phi K hK hI alpha) :=
    (OrdinaryFieldLocalGlobalUpperR32.finiteAmbient phi K hK hI alpha).toAmbient.field_isGalois
  exact CyclotomicLocalKummer.LocalModel.chooseModels hcompletion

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
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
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
  (hKeq : K = cyclotomicField 12)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
variable (alphaUnit : cyclotomicClosureˣ)
  (hinv : ∀ g, chi (((automorphism (pointEnd L sigma) f hf)) g) = chi g)
  (models : Models ((automorphism (pointEnd L sigma) f hf)) K hK hI alphaUnit)
variable (hBH : ∀ H : Subgroup (Ambient ((automorphism (pointEnd L sigma) f hf))), BrauerRealisationInput H)
variable (Fp E : Type*) [Field Fp] [Finite Fp] [Field E] [Algebra Fp E] [hCharOriginal : CharP E p]
  (hquad : Module.finrank Fp E = 2) (hcard : Nat.card Fp = p)
  (hsubsystem : PrimeSubsystemInput (pointEnd L sigma) Fp E p hquad)
variable (UG : Set (Irr (fixed (pointEnd L sigma) f))) (omegaG : UG → ℂ)

include hCharOriginal F hphi hAmbient A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hocc hlambdaK hchiK hKeq hinv hBH hcard hsubsystem in
/-- The original toral HC series has the manuscript's matched relation,
including the cyclic order-twelve intersection and its faithful K12 line.
The upper return, lower geometry and C12 element are all deductions. -/
theorem toral_original_conclusion
    (models : Models (phi) K hK hI alphaUnit)
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (halpha : (((alphaUnit : cyclotomicClosure) : ℂ)) ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    OrdinaryFieldOriginalLowerR33.Conclusion (pointEnd L sigma) f hf chi := by
  obtain ⟨z, hz⟩ := prime_subsystem_order_twelve
    (pointEnd L sigma) Fp E p hquad hcard hsubsystem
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
  apply OrdinaryFieldOriginalLowerR33.exists_original_lower_matched
    F0 L G sigma hLang hDomain f hf A.order hfaith z hz 1 (by simp)
    alphaUnit halpha chi Z hZn hAmbient hBH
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
  (q0 : Kˣ) (hq : (q0 : K) = (p : K) ^ f) (a : ℤ)
  (xi : ℂ) (hxi : xi ^ 12 = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) =
    xi * ((q0 : K) : ℂ) ^ a)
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

include hCharOriginal hAmbient A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hNL hQL hocc hlambdaK hchiK hKeq hinv hBH hcard hsubsystem
  hq hxi hfull hFrob in
/-- The non-toral original HC series has the same manuscript conclusion.
The full signed Frobenius family is used over the actual K-completions;
its local and global returns are constructed using the same alpha. -/
theorem nontoral_original_conclusion
    (halpha : (((alphaUnit : cyclotomicClosure) : ℂ)) ^ f = xi)
    (D : ∀ v : Places (phi) K hK hI alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) H0 psi f
        (Units.map (iK v).toMonoidHom (bK)) (Units.map (iK v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues (phi) (C.levi J) ((FA).levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH hquot K hlambdaK (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : Coeff, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alphaUnit).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier (phi) (C.levi J) 1)
        (models v).closure j) :
    OrdinaryFieldOriginalLowerR33.Conclusion (pointEnd L sigma) f hf chi := by
  obtain ⟨z, hz⟩ := prime_subsystem_order_twelve
    (pointEnd L sigma) Fp E p hquad hcard hsubsystem
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action (phi)) := by
    rw [G2OriginalIsolatedOddR29.action_eq (phi) f A]
    exact A.equivalence.injective
  obtain ⟨Z, hZn, hreturns⟩ := OrdinaryFieldCarterGlobalR33.exists_nontoral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := FA) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := A.order) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (a := a) (xi := xi) (alpha := ((alphaUnit : cyclotomicClosure) : ℂ))
    (m := 12) (hm := by decide) (hxi := hxi) (hfull := hfull) (halpha := halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob) (hK := hK) (hI := hI)
    (alphaUnit := alphaUnit) (halphaUnit := rfl) (hinv := hinv) (models := models) D hcompare
  apply OrdinaryFieldOriginalLowerR33.exists_original_lower_matched
    F0 L G sigma hLang hDomain f hf A.order hfaith z hz xi hxi
    alphaUnit halpha chi Z hZn hAmbient hBH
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

include hCharOriginal F hphi hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hocc hlambdaK hchiK hKeq hinv hBH hcard hsubsystem in
/-- In the toral branch the normalization root is chosen natively as one. -/
theorem toral_original_from_uniform
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    OrdinaryFieldOriginalLowerR33.Conclusion (pointEnd L sigma) f hf chi := by
  exact toral_original_conclusion
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hphi := hphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc)
    (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK) (hK := hK) (hI := hI)
    (hinv := hinv) (hBH := hBH) (Fp := Fp) (E := E) (hquad := hquad)
    (hcard := hcard) (hsubsystem := hsubsystem) (UG := UG) (omegaG := omegaG)
    (alphaUnit := 1) (models := uniformModels 1) hlambda (by simp) hFrobOne

include hCharOriginal hAmbient hcompletion A hLang hDomain hconnected hproduct htwo hunramified hequal hG1 hG2
  hcusp hHP hHL hNL hQL hocc hlambdaK hchiK hKeq hinv hBH hcard hsubsystem
  hq hxi hfull hFrob in
/-- Original cohomological data vary only by coefficient extension. Choose
one alpha after the fixed original xi, then derive both upper and lower data. -/
theorem nontoral_original_from_uniform
    (uniformD : ∀ (alpha : cyclotomicClosureˣ) (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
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
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (uniformModels alpha v).closure),
      (∀ x : coefficientField (phi) K hK hI alpha, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alpha).toAmbient.field_le_closure x) =
          (uniformModels alpha v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier (phi) (C.levi J) 1)
        (uniformModels alpha v).closure j) :
    OrdinaryFieldOriginalLowerR33.Conclusion (pointEnd L sigma) f hf chi := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq xi hf
  obtain ⟨alpha, he⟩ := SameRootCyclotomicLineR29.exists_same_root_unit z xi f 12
    hf (by decide) hz hxi
  have halpha : ((alpha : cyclotomicClosure) : ℂ) ^ f = xi := by rw [he]; exact hz
  exact nontoral_original_conclusion
    (F0 := F0) (L := L) (G := G) (sigma := sigma) (hLang := hLang) (hDomain := hDomain)
    (f := f) (hf := hf) (A := A) (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hphi := hphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc)
    (K := K) (hKeq := hKeq) (hlambdaK := hlambdaK) (hchiK := hchiK) (hK := hK) (hI := hI)
    (hinv := hinv) (hBH := hBH) (Fp := Fp) (E := E) (hquad := hquad)
    (hcard := hcard) (hsubsystem := hsubsystem) (UG := UG) (omegaG := omegaG)
    (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (bLambda := bLambda) (q0 := q0) (hq := hq) (a := a) (xi := xi) (hxi := hxi)
    (hfull := hfull) (hFrob := hFrob) (alphaUnit := alpha) (models := uniformModels alpha)
    halpha (uniformD alpha) (uniformCompare alpha)

end Original
end Feit.OrdinaryFieldOriginalConclusionR33
