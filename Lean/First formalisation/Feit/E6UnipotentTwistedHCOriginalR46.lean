import Feit.E6TwistedHCGlobalR38
import Feit.E6UnipotentTwistedOriginalDataR46

/-! Original twisted E6 unipotent source conclusions. The actual signed
F-squared cuspidal family or literal toral HC constituent constructs ONE
upper extension before coefficient automorphisms. Its SAME alpha and
quotient return feed the original lower carrier and covering-character
stabilizer. No upper extension, lower line, common return or matched
conclusion is a source assumption. OriginalData is only the explicit
published structural and character dictionary; family census is separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentTwistedHCOriginalR46
open E6UnipotentTwistedOriginalDataR46
open NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33

variable {A W Q Index : Type} [Group A]
  (D : CosetMinimumSource W Q)
  (F sigma gamma : A →* A) (f : ℕ)
  (hF : ∀ x, F x = gamma (sigma^[f] x))
  (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
  (lift : W → A) (hprime : ∀ w, sigma (lift w) = lift w)
  (hgraph : ∀ w, gamma (lift w) = lift (D.graphW w))
  [Fintype (SkewFixedPoints.fixedSubgroup F)]
  (P L U : Subgroup (SkewFixedPoints.fixedSubgroup F))
  (hLP : L ≤ P) (hUP : U ≤ P) (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U,
    (p : SkewFixedPoints.fixedSubgroup F) = l * u)
  [(U.subgroupOf P).Normal]
  (hP : P.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = P)
  (hL : L.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = L)
  (hU : U.map (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom = U)
  (dimension : Index → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : Index → Type*) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : Index)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "HL" => carrier (phi) L 1
local notation "NL" => Subgroup.subgroupOf (lower (phi) L) (carrier (phi) L 1)
local notation "lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk (dimension k) (rho k) (source.irreducible k))
    (MulEquiv.symm (lowerEquiv (phi) L 1)))

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchiK : chi.field ≤ K) (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)).field ≤ K)
  (hinv : ∀ s, chi ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) s) = chi s)
  (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
  (p : ℕ) (hp : p.Prime)
  {H : Type*} [Group H] [Finite H] (pi : L →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH)
  (b q0 : Kˣ) (xi sqrtP : K) (m : ℤ)
  (hsqrt : sqrtP ^ 2 = (p : K))
  (hb : (b : K) = xi * ((p : K) ^ f) ^ m)
  (hq : (q0 : K) = (p : K) ^ (2 * f))
  (alpha : cyclotomicClosureˣ)
  (halpha : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = (xi : ℂ))
  (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI alpha)
  (hAmbient : BrauerRealisationInput (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hHL : BrauerRealisationInput (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
  (hNL : BrauerRealisationInput (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
  (hQL : letI := lowerNormal (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 hL (Subgroup.one_mem _)
    BrauerRealisationInput ((carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1) ⧸ (Subgroup.subgroupOf (lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L) (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))))

local notation "E" => coefficientField (phi) K hK hI alpha
local notation "Base" => baseField (phi) K hK hI alpha
local notation "iK" => localBaseEmbedding (phi) K hK hI alpha
local notation "values" => OriginalAdjointLocalValuesR29.localValues
  (phi) L hL pi psi (lambda) thetaH hquot K hLambdaK

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hP hL hU hinv horder hp hsqrt hb hq halpha hchiK hLambdaK hquot hHL hNL hQL hAmbient in
/-- All non-toral original branches use their literal full signed F-squared family. -/
theorem original_nontoral_matched
    (O : OriginalData (phi) chi f K alpha)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family : ∀ v : Places (phi) K hK hI alpha,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (Base)) H psi (2 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0) (values (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI alpha).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    ∃ T : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  obtain ⟨X, hX, hReturn⟩ := E6TwistedHCGlobalR38.exists_nontoral_global
    (D := D) (F := F) (sigma := sigma) (gamma := gamma) (f := f)
    (hF := hF) (hcomm := hcomm) (hbij := hbij) (lift := lift)
    (hprime := hprime) (hgraph := hgraph) (P := P) (L := L) (U := U)
    (hLP := hLP) (hUP := hUP) (hdis := hdis) (hfactor := hfactor)
    (hP := hP) (hL := hL) (hU := hU) (dimension := dimension) (rho := rho)
    (I := I) (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed)
    (source := source) (k := k) (K := K) (hK := hK) (hI := hI) (chi := chi)
    (hchiK := hchiK) (hLambdaK := hLambdaK) (hinv := hinv)
    (horder := horder) (p := p) (hp := hp) (alpha := alpha)
    (models := models) (hAmbient := hAmbient) (hHL := hHL)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (b := b) (q0 := q0) (xi := xi) (sqrtP := sqrtP) (m := m)
    (hsqrt := hsqrt) (hb := hb) (hq := hq) (halpha := halpha)
    (hNL := hNL) (hQL := hQL) hocc family hcompare
  exact O.finish hK hAmbient X hX hReturn

include hP hL hU hinv horder hp hchiK hLambdaK hHL hI models hAmbient in
/-- Principal-series original branches use actual HC occurrence and trivial source line. -/
theorem original_toral_matched
    (O : OriginalData (phi) chi f K alpha)
    (hlambda : ∀ l : L, (lambda) l = 1)
    (halphaOne : (((alpha : cyclotomicClosure) : ℂ)) ^ (2 * f) = 1)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0) :
    ∃ T : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  obtain ⟨X, hX, hReturn⟩ := E6TwistedHCGlobalR38.exists_toral_global
    (D := D) (F := F) (sigma := sigma) (gamma := gamma) (f := f)
    (hF := hF) (hcomm := hcomm) (hbij := hbij) (lift := lift)
    (hprime := hprime) (hgraph := hgraph) (P := P) (L := L) (U := U)
    (hLP := hLP) (hUP := hUP) (hdis := hdis) (hfactor := hfactor)
    (hP := hP) (hL := hL) (hU := hU) (dimension := dimension) (rho := rho)
    (I := I) (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed)
    (source := source) (k := k) (K := K) (hK := hK) (hI := hI) (chi := chi)
    (hchiK := hchiK) (hLambdaK := hLambdaK) (hinv := hinv)
    (horder := horder) (p := p) (hp := hp) (alpha := alpha)
    (models := models) (hAmbient := hAmbient) (hHL := hHL)
    hlambda halphaOne hocc
  exact O.finish hK hAmbient X hX hReturn

end Feit.E6UnipotentTwistedHCOriginalR46
