import Feit.SourceTwistedDUnipotentR36
import Feit.TypeASourceTransportR43
import Feit.ChiefFactorSource

/-! Original twisted-D unipotent constructors applied to the SAME cover.
Both branches build the original witness internally. Exact model/cover
isomorphism and trace dictionaries transport it to the prescribed character.
Actual raw population and classification remain separate; Type0 models only.
Exceptional D4(2) and split noncyclic triality are separate branches. -/
noncomputable section
set_option Elab.async false
namespace Feit.TwistedDOriginalCoverClausesR54
open CyclicAutomorphismAmbient

private theorem restrict_to_cover
    {M : Type} [Group M] (chi : Irr M)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier) (e : M ≃* cover.Carrier)
    (htrace : ∀ m, chi m = rho0.character (e m))
    (P : CyclotomicMatchedPairRealization M chi.realization (characterStabilizer chi))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hB : B ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  have ht : ∀ m, chi.realization.character m = rho0.character (e m) := by
    simpa only [Irr.realization_character] using htrace
  have hs : characterStabilizer chi = chi.realization.automorphismStabilizer := by
    ext a
    change (∀ m, chi (a m) = chi m) ↔
      (∀ m, chi.realization.character (a m) = chi.realization.character m)
    rw [Irr.realization_character]
  have ha : (characterStabilizer chi).map (MulAut.congr e).toMonoidHom =
      rho0.automorphismStabilizer := by
    rw [hs]
    exact TypeASourceTransportR43.stabilizer_map_of_trace rho0 e ht
  let P0 := TypeASourceTransportR43.onEquiv P rho0 e ht _ ha
  exact ⟨TypeASourceTransportR43.restrictAction P0
    (B.comap (outerAutomorphismMap cover.Carrier))
    ((rho0.outer_subgroup_le_stabilizer_image_iff B).mp hB)
    (TypeASourceTransportR43.inner_mem_outer_preimage B)⟩

namespace Principal

open Matrix Representation CyclicAutomorphismAmbient
open scoped MatrixGroups
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open TrialityUnipotentNormCarrierR32 FieldPrimeCyclicTwelveMatricesR32


variable {A W Q K : Type} [Group A]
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

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)

include source hP hL hU hAmbient hBH in
/-- Call the raw original constructor, then preserve its same trace and cover. -/
theorem prescribed_cover_clause
    (hdim : dimension k = 1)
    (hrho : rho k = Representation.trivial ℂ L (Fin (dimension k) → ℂ))
    (chi : Irr S) (hchi : chi.field = ⊥)
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (2 * f))
    (iota : SL(3, ZMod 2) →* S) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, (phi) (iota M) = iota M)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier)
    (e : (SkewFixedPoints.fixedSubgroup F) ≃* cover.Carrier)
    (htrace : ∀ m, chi m = rho0.character (e m))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨W0⟩ := Feit.SourceTwistedDPrincipalR36.exists_original_principal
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
  exact restrict_to_cover chi simple cover rho0 e htrace W0.realization B hB

end Principal

namespace Nontoral

open NumberField IsDedekindDomain Representation CyclicAutomorphismAmbient
open TwistedHarishChandraCommutantR28 TwistedFixedPairR28
open ParabolicLeviProjectionR13 (inflate)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open TrialityUnipotentNormCarrierR32 FieldPrimeCyclicTwelveMatricesR32
open scoped MatrixGroups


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
  (I BIdx : Index → Type) (relativeCoset : ∀ k, I k → Q)
  (hfixed : ∀ k i, D.graphQ (relativeCoset k i) = relativeCoset k i)
  (source : UnipotentCuspidalSupportSource D F sigma gamma f hF lift hprime hgraph
    P L U hLP hUP hdis hfactor dimension rho I BIdx relativeCoset hfixed)
  (k : Index)

local notation "S" => SkewFixedPoints.fixedSubgroup F
local notation "phi" => CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij
local notation "Z" => inflate P L U hLP hUP hdis hfactor (rho k)
local notation "HL" => carrier (phi) L 1
local notation "NL" => Subgroup.subgroupOf (CyclicLiftGeometryR14.lower (phi) L) (carrier (phi) L 1)
local notation "lambda" => CyclicLeviCharacterLineR28.sourceCharacter L (rho k) (source.irreducible k)
local notation "theta" => Irr.ofOrdinary (OrdinaryIrreducibleCharacter.pullbackOfEquiv
  (OrdinaryIrreducibleCharacter.mk (dimension k) (rho k) (source.irreducible k))
    (MulEquiv.symm (lowerEquiv (phi) L 1)))

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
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

local notation "E" => coefficientField (phi) K hK hI 1
local notation "Base" => baseField (phi) K hK hI 1
local notation "iK" => localBaseEmbedding (phi) K hK hI 1
local notation "values" => OriginalAdjointLocalValuesR29.localValues
  (phi) L hL pi psi (lambda) thetaH hquot K hLambdaK

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hP hL hU hinv horder hb hq hchiK hLambdaK hquot hHL hNL hQL hAmbient in
/-- Call the raw original constructor, then preserve its same trace and cover. -/
theorem prescribed_cover_clause
    (hocc : Feit.characterInnerProduct
      (Representation.ind P.subtype (Z)).character (chi : S → ℂ) ≠ 0)
    (family : ∀ v : Places (phi) K hK hI 1,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (Base)) H psi (2 * f)
        (Units.map (iK v).toMonoidHom b) (Units.map (iK v).toMonoidHom q0) (values (iK v)))
    (hcompare : ∀ (v : Places (phi) K hK hI 1),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient (phi) K hK hI 1).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j)
    (hK4 : K = cyclotomicField 4)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition (phi) (2 * f))
    (iota : SL(3, ZMod 2) →* S) (hiota : Function.Injective iota)
    (hprimeField : ∀ M, (phi) (iota M) = iota M)
    (hBH : ∀ H0 : Subgroup (Ambient (phi)), BrauerRealisationInput H0)
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (rho0 : OrdinaryIrreducibleCharacter cover.Carrier)
    (e : (SkewFixedPoints.fixedSubgroup F) ≃* cover.Carrier)
    (htrace : ∀ m, chi m = rho0.character (e m))
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (_hnil : Group.IsNilpotent B)
    (hB : B ≤ rho0.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier rho0
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  obtain ⟨W0⟩ := Feit.SourceTwistedDUnipotentR36.exists_original_nontoral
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
  exact restrict_to_cover chi simple cover rho0 e htrace W0.realization B hB

end Nontoral

end Feit.TwistedDOriginalCoverClausesR54
