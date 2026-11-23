import Feit.OddOrthogonalHCUpperR34
import Feit.OddSymplecticFromUpperR34

/-! The original odd-C conclusion from original HC inputs and the literal
two-plane construction. Both HC branches produce the original Sp/PSp matched
pair with lower field Q(i) and degree one. No upper character, return,
lower line or matched pair is assumed. Cited source dictionaries remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddSymplecticOriginalConclusionR34
open Representation NumberField IsDedekindDomain CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open OrdinaryFieldOriginalConclusionR33
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

open Matrix OddSymplecticTwoPlaneR34 OddSymplecticTorusR34 FiniteFieldFixedMatricesR3
open scoped MatrixGroups
universe u
variable {D N : Type u} [Group D] [Fintype D] [Group N] [Finite N]
  {I X Y : Type*} [Fintype I]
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
  (hK4 : K = cyclotomicField 4)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K)
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (hcompletion : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField F.phi K hK hI alpha)
      (coefficientField F.phi K hK hI alpha))
  (UG : Set (Irr D)) (omegaG : UG → ℂ)

variable {F0 L G0 C0 E V : Type*} [Field F0] [Finite F0] [Field L]
  [Group G0] [CommGroup C0] [Field E] [Finite E] [Algebra k E]
  [Fintype V] [DecidableEq V]
  [Algebra F0 k] [Algebra.IsAlgebraic F0 k]
  [Algebra F0 L] [Algebra.IsAlgebraic F0 L] [IsAlgClosed L]
  (ek : k →+* L) (hcard : Nat.card k = Nat.card F0 ^ f) (h2k : (2 : k) ≠ 0)
  (p0 p1 : V) (hne : p1 ≠ p0)
  (rhoG : G0 →* GL (Fin 2 × V) k) (hrhoG : Function.Injective rhoG) (pi0 : G0 →* D)
  (first : SL(2, k) →* G0) (simultaneous : GL (Fin 2) k →* G0)
  (hfirst : ∀ M, (rhoG (first M) : Matrix (Fin 2 × V) (Fin 2 × V) k) = firstMatrix p0 M)
  (hsim : ∀ M, (rhoG (simultaneous M) : Matrix (Fin 2 × V) (Fin 2 × V) k) = sameMatrix M)
  (hker : ∀ g, pi0 g = 1 → ∃ c : kˣ, rhoG g = GeneralLinearGroup.scalar (Fin 2 × V) c)
  (qA : C0 →* GL (Fin 2) k)
  (hqcoord : ∀ z, ∃ a b : k, (qA z : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a])
  (hcases : (∃ es : (kˣ × kˣ) ≃* C0,
      ∀ a b, GeneralLinearGroup.det (qA (es (a, b))) = a * b) ∨
    (∃ en : Eˣ ≃* C0,
      ∀ z, GeneralLinearGroup.det (qA (en z)) = Units.map (Algebra.norm k (S := E)) z))
  (theta : D →* SquareClasses k)
  (htheta : ∀ M, theta (pi0 (simultaneous M)) = QuotientGroup.mk'
    (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det M))
  (hfirstS : ∀ M, theta (pi0 (first M)) = 1)
  (hnonabelian : ∃ a b : theta.ker, a * b ≠ b * a)
  (tauC : MulAut C0)
  (heFirst : ∀ M, F.phi (pi0 (first M)) = pi0 (first
    (SpecialLinearGroup.map (qFrobeniusEquiv F0 k).toRingHom M)))
  (heSim : ∀ M, F.phi (pi0 (simultaneous M)) = pi0 (simultaneous
    (GeneralLinearGroup.map (qFrobeniusEquiv F0 k).toRingHom M)))
  (heq : ∀ z, GeneralLinearGroup.map (qFrobeniusEquiv F0 k).toRingHom (qA z) = qA (tauC z))
  (AutB : Subgroup (MulAut N)) (hAutB : ∀ n : N, MulAut.conj n ∈ AutB)
  (act : Ambient F.phi ≃* AutB)
  (hS : (CyclicLiftGeometryR14.lower F.phi theta.ker).map act.toMonoidHom =
    CentralInflationGeometryR11.innerSubgroup AutB hAutB)
  (cover : N →* D)
  (hinner : ∀ n : N, act.symm (CentralInflationGeometryR11.innerMap AutB hAutB n) =
    SemidirectProduct.inl (cover n))
  (rhoS0 : Irr theta.ker) (hrestriction : ∀ s : theta.ker, rhoD s = rhoS0 s)
  (chi : OrdinaryIrreducibleCharacter N)
  (hInflation : ∀ n : N, rhoD (cover n) = chi.character n)
  (hAH : ∀ H : Subgroup (Ambient F.phi), BrauerRealisationInput H)
  (hBB : BrauerRealisationInput AutB)
  (hBH : ∀ H : Subgroup AutB, BrauerRealisationInput H)

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hA hHP hHL
  hf horder hchi hinv hocc hlambdaK hcompletion hK4
  ek hcard h2k hne hrhoG hfirst hsim hker hqcoord hcases htheta hfirstS
  hnonabelian heFirst heSim heq hS hinner hrestriction hInflation hAH hBB hBH in
/-- The original toral HC branch yields the original Sp/PSp matched pair over Q(i). -/
theorem toral_from_original
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Q : CyclotomicMatchedPairRealization N chi AutB,
      Q.pair.alpha.field = cyclotomicField 4 ∧ Q.pair.alpha.degree = 1 := by
  obtain ⟨alpha, hchoice, Z, hZn, hreturns⟩ :=
    OddOrthogonalHCUpperR34.toral_from_original
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (f := f) (hf := hf) (horder := horder)
    (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hA := hA) (hHP := hHP) (hHL := hHL) (rhoD := rhoD)
    (hchi := hchi) (hinv := hinv) (hocc := hocc) (K := K)
    (hlambdaK := hlambdaK) (hK := hK) (hI := hI) (hcompletion := hcompletion)
    (UG := UG) (omegaG := omegaG)
    hlambda hFrobOne
  refine OddSymplecticFromUpperR34.from_original_upper ek f hf hcard h2k p0 p1 hne
    rhoG hrhoG pi0 first simultaneous hfirst hsim hker qA hqcoord hcases
    theta htheta hfirstS hnonabelian F.phi horder tauC heFirst heSim heq
    AutB hAutB act hS cover hinner rhoD rhoS0 hrestriction chi hInflation hA hAH hBB hBH
    alpha hchoice Z hZn ?_
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by simpa only [hK4] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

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
  hNL hQL hf horder hchi hinv hocc hlambdaK hcompletion hK4
  ek hcard h2k hne hrhoG hfirst hsim hker hqcoord hcases htheta hfirstS
  hnonabelian heFirst heSim heq hS hinner hrestriction hInflation hAH hBB hBH hq hsign hfull hFrob in
/-- The original cuspidal quotient yields the original Sp/PSp matched pair with the same signed root. -/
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
    ∃ Q : CyclotomicMatchedPairRealization N chi AutB,
      Q.pair.alpha.field = cyclotomicField 4 ∧ Q.pair.alpha.degree = 1 := by
  obtain ⟨alpha, hchoice, Z, hZn, hreturns⟩ :=
    OddOrthogonalHCUpperR34.nontoral_from_original
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (f := f) (hf := hf) (horder := horder)
    (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hA := hA) (hHP := hHP) (hHL := hHL) (rhoD := rhoD)
    (hchi := hchi) (hinv := hinv) (hocc := hocc) (K := K)
    (hlambdaK := hlambdaK) (hK := hK) (hI := hI) (hcompletion := hcompletion)
    (UG := UG) (omegaG := omegaG)
    (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH)
    (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq) (a := a)
    (xi := xi) (hsign := hsign) (hfull := hfull) (hFrob := hFrob)
    uniformD uniformCompare
  refine OddSymplecticFromUpperR34.from_original_upper ek f hf hcard h2k p0 p1 hne
    rhoG hrhoG pi0 first simultaneous hfirst hsim hker qA hqcoord hcases
    theta htheta hfirstS hnonabelian F.phi horder tauC heFirst heSim heq
    AutB hAutB act hS cover hinner rhoD rhoS0 hrestriction chi hInflation hA hAH hBB hBH
    alpha hchoice Z hZn ?_
  intro tau hfix
  have hfixK : FixesFieldInCyclotomicClosure K tau := by simpa only [hK4] using hfix
  let t : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨tau, (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
      ((fixesFieldInCyclotomicClosure_iff hK tau).mp hfixK)⟩
  exact hreturns t

end Feit.OddSymplecticOriginalConclusionR34
