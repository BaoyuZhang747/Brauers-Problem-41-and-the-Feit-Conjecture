import Feit.EvenDOriginalCasesPartialR54
import Feit.TwistedDOriginalCoverClausesR54

/-! Extend the immutable partial characteristic-two dispatcher by the two
original twisted-D unipotent applications. Payloads are primitive original
antecedents, with the same model/cover isomorphism and prescribed trace.
Actual case population, split unipotent and triality remain INTERNAL/open. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDTwistedOriginalCasesR54
open Matrix NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32 FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups
attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

inductive RawCase (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) : Prop where
  | previous (D : EvenDOriginalCasesPartialR54.RawCase simple cover rho0) : RawCase simple cover rho0
  | principal
  {A W Q K : Type} [Group A]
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
  (dimension : K → ℕ)
  (rho : ∀ k, Representation ℂ L (Fin (dimension k) → ℂ))
  (I BIdx : K → Type) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : K)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hBH : ∀ H : Subgroup
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)),
    BrauerRealisationInput H)
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (chi : Irr (SkewFixedPoints.fixedSubgroup F)) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype ((inflate P L U hLP hUP hdis hfactor (rho k)))).character (chi : (SkewFixedPoints.fixedSubgroup F) → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) (2 * f))
    (iota : SL(3, ZMod 2) →* (SkewFixedPoints.fixedSubgroup F)) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) (iota M) = iota M)
    (e : (SkewFixedPoints.fixedSubgroup F) ≃* cover.Carrier)
    (htrace : ∀ m, chi m = rho0.character (e m)) : RawCase simple cover rho0

  | nontoral
  {A W Q Index : Type} [Group A]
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
  (I BIdx : Index → Type) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : Index)
  (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
  (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (chi : Irr (SkewFixedPoints.fixedSubgroup F))
  (hchiK : chi.field ≤ K)
  (hLambdaK : (CyclicLeviCharacterLineR28.sourceCharacter L (rho k)
    (source.irreducible k)).field ≤ K)
  (hinv : ∀ s, chi (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij s) = chi s)
  (horder : orderOf (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) = 2 * f)
  {H : Type} [Group H] [Finite H] (pi : L →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input
    (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi
    (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH)
  (b q0 : Kˣ) (a : ℤ) (hb : b = q0 ^ a) (hq : (q0 : K) = (2 : K) ^ (2 * f))
  (models : Models (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1)
  (hAmbient : BrauerRealisationInput
    (Ambient (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)))
  (hHL : BrauerRealisationInput
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1))
  (hNL : BrauerRealisationInput (Subgroup.subgroupOf
    (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L)
    (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
  (hQL : letI := (CyclicLiftQuotientR14.lowerNormal
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 hL (Subgroup.one_mem _))
    BrauerRealisationInput
      (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1 ⧸
        Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L)
          (carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)))
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype ((inflate P L U hLP hUP hdis hfactor (rho k)))).character (chi : (SkewFixedPoints.fixedSubgroup F) → ℂ) ≠ 0)
    (family : ∀ v : Places ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) K hK hI 1,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion ((baseField (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1))) H psi (2 * f)
        (Units.map ((localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1) v).toMonoidHom b) (Units.map ((localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1) v).toMonoidHom q0) ((OriginalAdjointLocalValuesR29.localValues (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L hL pi psi (CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)) thetaH hquot K hLambdaK) ((localBaseEmbedding (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1) v)))
    (hcompare : ∀ (v : Places ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) K hK hI 1),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : (coefficientField (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) K hK hI 1), j (IntermediateField.inclusion
        (finiteAmbient ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) K hK hI 1).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input ((carrier (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij) L 1)) (models v).closure j)
    (hK4 : K = cyclotomicField 4)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) (2 * f))
    (iota : SL(3, ZMod 2) →* (SkewFixedPoints.fixedSubgroup F)) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij)) (iota M) = iota M)
    (hBH : ∀ H0 : Subgroup (Ambient ((CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij))), BrauerRealisationInput H0)
    (e : (SkewFixedPoints.fixedSubgroup F) ≃* cover.Carrier)
    (htrace : ∀ m, chi m = rho0.character (e m)) : RawCase simple cover rho0

theorem prescribed_cover_clause (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple) (rho0 : OrdinaryIrreducibleCharacter cover.Carrier)
    (data : RawCase simple cover rho0)
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent B)
    (hB : B ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  cases data with
  | previous D => exact EvenDOriginalCasesPartialR54.prescribed_cover_clause simple cover rho0 D B hnil hB
  | principal D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor hP hL hU dimension rho I BIdx relativeCoset hfixed source k hAmbient hBH hdim hrho chi hchi hocc recognition iota hiota hprimeField e htrace =>
      exact TwistedDOriginalCoverClausesR54.Principal.prescribed_cover_clause
        (D := D) (F := F) (sigma := sigma) (gamma := gamma)
        (f := f) (hF := hF) (hcomm := hcomm) (hbij := hbij)
        (lift := lift) (hprime := hprime) (hgraph := hgraph) (P := P)
        (L := L) (U := U) (hLP := hLP) (hUP := hUP)
        (hdis := hdis) (hfactor := hfactor) (hP := hP) (hL := hL)
        (hU := hU) (dimension := dimension) (rho := rho) (I := I)
        (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed) (source := source)
        (k := k) (hAmbient := hAmbient) (hBH := hBH) (hdim := hdim)
        (hrho := hrho) (chi := chi) (hchi := hchi) (hocc := hocc)
        (recognition := recognition) (iota := iota) (hiota := hiota) (hprimeField := hprimeField)
        (simple := simple) (cover := cover) (rho0 := rho0) (e := e) (htrace := htrace)
        (B := B) (_hnil := hnil) (hB := hB)

  | nontoral D F sigma gamma f hF hcomm hbij lift hprime hgraph P L U hLP hUP hdis hfactor hP hL hU dimension rho I BIdx relativeCoset hfixed source k K hK hI chi hchiK hLambdaK hinv horder pi psi thetaH hquot b q0 a hb hq models hAmbient hHL hNL hQL hocc family hcompare hK4 recognition iota hiota hprimeField hBH e htrace =>
      exact TwistedDOriginalCoverClausesR54.Nontoral.prescribed_cover_clause
        (D := D) (F := F) (sigma := sigma) (gamma := gamma)
        (f := f) (hF := hF) (hcomm := hcomm) (hbij := hbij)
        (lift := lift) (hprime := hprime) (hgraph := hgraph) (P := P)
        (L := L) (U := U) (hLP := hLP) (hUP := hUP)
        (hdis := hdis) (hfactor := hfactor) (hP := hP) (hL := hL)
        (hU := hU) (dimension := dimension) (rho := rho) (I := I)
        (BIdx := BIdx) (relativeCoset := relativeCoset) (hfixed := hfixed) (source := source)
        (k := k) (K := K) (hK := hK) (hI := hI)
        (chi := chi) (hchiK := hchiK) (hLambdaK := hLambdaK) (hinv := hinv)
        (horder := horder) (pi := pi) (psi := psi) (thetaH := thetaH)
        (hquot := hquot) (b := b) (q0 := q0) (a := a)
        (hb := hb) (hq := hq) (models := models) (hAmbient := hAmbient)
        (hHL := hHL) (hNL := hNL) (hQL := hQL) (hocc := hocc)
        (family := family) (hcompare := hcompare) (hK4 := hK4) (recognition := recognition)
        (iota := iota) (hiota := hiota) (hprimeField := hprimeField) (hBH := hBH)
        (simple := simple) (cover := cover) (rho0 := rho0) (e := e) (htrace := htrace)
        (B := B) (_hnil := hnil) (hB := hB)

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

end Feit.EvenDTwistedOriginalCasesR54
