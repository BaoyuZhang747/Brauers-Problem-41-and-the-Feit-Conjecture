import Feit.B3ConnectedOriginalFamilyCanonicalMatchedR50
import Feit.OddOrthogonalHCUpperR34

/-! Attach the retained unipotent SO5 HC producer to the SAME connected
B3 twelve-character family. The same cuspidal tau, extension Z and signed
root alpha serve both residual labels; they are chosen before sigma.
No extension, all-return statement, matched pair or family conclusion is
assumed. The rank-two producer is applied to tau before its epsilon twist.
All retained Carter/HL/Jordan/geometry/actor inputs remain explicit; this
theorem does not declare every interface field a cited background theorem,
and does not exhaust the other B3 series or exceptional universal cover. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedFromRankTwoSourceR54
open Representation StandardMatrixProductCornerR2
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3ConnectedOriginalPrincipalModelR50
open B3ConnectedOriginalHeckeDescentR50 CoxeterHeckePresentationR2
open HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {D N H Param : Type} [Group D] [Fintype D] [Group N] [Finite N]
  [Group H] [Fintype H]
  (Borel : Subgroup D) (betaB : Borel →* ℂˣ)
  (hbetaQ : ∀ b, ∃ c : ℚ, (betaB b : ℂ) = (c : ℂ))
  (Kcoeff : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype Borel := Fintype.ofFinite Borel
local instance fieldAdd : AddCommGroup (fieldSpace Borel betaB hbetaQ Kcoeff) :=
  Submodule.addCommGroup (Representation.coindV Borel.subtype (fieldLine Borel betaB hbetaQ Kcoeff))
local instance fieldModule : Module Kcoeff (fieldSpace Borel betaB hbetaQ Kcoeff) :=
  Submodule.module (Representation.coindV Borel.subtype (fieldLine Borel betaB hbetaQ Kcoeff))
local instance originalAdd : AddCommGroup (Space Borel betaB) :=
  Submodule.addCommGroup (Representation.coindV Borel.subtype (linearCharacterRepresentation betaB))
local instance originalModule : Module ℂ (Space Borel betaB) :=
  Submodule.module (Representation.coindV Borel.subtype (linearCharacterRepresentation betaB))

variable (CM : CoxeterMatrix (Fin 1 ⊕ Fin 2)) (qParam : ℚ)
  (hCMleft : ∀ i j : Fin 1, CM (Sum.inl i) (Sum.inl j) = sourceBMatrix 1 i j)
  (hCMright : ∀ i j : Fin 2, CM (Sum.inr i) (Sum.inr j) = sourceBMatrix 2 i j)
  (hCMcross : ∀ (i : Fin 1) (j : Fin 2), CM (Sum.inl i) (Sum.inr j) = 2)
  (TK : (Fin 1 ⊕ Fin 2) → IntertwiningMap
    (fieldInduction Borel betaB hbetaQ Kcoeff) (fieldInduction Borel betaB hbetaQ Kcoeff))
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ CM
      (fun _ => algebraMap Kcoeff ℂ (algebraMap ℚ Kcoeff qParam)) ≃ₐ[ℂ]
    IntertwiningMap (original Borel betaB) (original Borel betaB))
  (Avg : (Fin 1 ⊕ Fin 2) → Subgroup D)
  (rep : (Fin 1 ⊕ Fin 2) → D) (coeff : (Fin 1 ⊕ Fin 2) → Kcoeff)
  (hCoeffAvg : ∀ i (f : fieldSpace Borel betaB hbetaQ Kcoeff),
    (TK i f).val = coeff i • theta (K := Kcoeff) (Avg i) (rep i) f.val)
  (hComplexAvg : ∀ i (f : Space Borel betaB),
    (Phi (generator ℂ CM (fun _ => algebraMap Kcoeff ℂ (algebraMap ℚ Kcoeff qParam)) i) f).val =
      algebraMap Kcoeff ℂ (coeff i) • theta (K := ℂ) (Avg i) (rep i) f.val)
  (phi : MulAut D) (hBorel : Borel.map phi.toMonoidHom = Borel)
  (hbetaField : ∀ b : Borel, betaB (subgroupEquiv phi Borel Borel hBorel b) = betaB b)
  (hAvg : ∀ i, (Avg i).map phi.toMonoidHom = Avg i)
  (hRep : ∀ i, phi (rep i) = rep i)

open Matrix FiniteFieldFixedMatricesR3 CyclicAutomorphismAmbient
open OddSymplecticTwoPlaneR34 OddSymplecticTorusR34
open B3ConnectedOriginalResidualReturnR50 B3ConnectedOriginalSeriesR50
open E6LiteralNormalRestrictionR44 (embedded)
open CentralInflationGeometryR11 (innerMap innerSubgroup)
open scoped MatrixGroups

variable {G4 C F k Lbar E I : Type*} [Group G4] [CommGroup C]
  [Field F] [Finite F] [Field k] [Finite k] [Field Lbar]
  [Algebra F k] [Algebra.IsAlgebraic F k]
  [Algebra F Lbar] [Algebra.IsAlgebraic F Lbar] [IsAlgClosed Lbar]
  [Field E] [Finite E] [Algebra k E] [Fintype I] [DecidableEq I]

open Representation NumberField IsDedekindDomain CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open OrdinaryFieldOriginalConclusionR33
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)



attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hCMleft hCMright hCMcross hCoeffAvg hComplexAvg hBorel hbetaField hAvg hRep in
theorem original_family_from_rank_two_source
    (hBasis : TypeBBasisInput.{0}) (hAbsolute : TypeBAbsoluteSimpleInput.{0,0})
    (hqParam : 0 < qParam) (hKcoeff : Kcoeff = ⊥)
    (ek : k →+* Lbar) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card k = Nat.card F ^ f) (h2k : (2 : k) ≠ 0)
    (p0 p1 : I) (hne : p1 ≠ p0)
    (rho : G4 →* GL (Fin 2 × I) k) (hrho : Function.Injective rho) (pi4 : G4 →* D)
    (first : SL(2, k) →* G4) (simultaneous : GL (Fin 2) k →* G4)
    (hfirst : ∀ M, (rho (first M) : Matrix (Fin 2 × I) (Fin 2 × I) k) = firstMatrix p0 M)
    (hsim : ∀ A, (rho (simultaneous A) : Matrix (Fin 2 × I) (Fin 2 × I) k) = sameMatrix A)
    (hker : ∀ g, pi4 g = 1 → ∃ c : kˣ, rho g = GeneralLinearGroup.scalar (Fin 2 × I) c)
    (torus : C →* GL (Fin 2) k)
    (htoruscoord : ∀ z, ∃ a b : k, (torus z : Matrix (Fin 2) (Fin 2) k) = !![a, -b; b, a])
    (hcases : (∃ es : (kˣ × kˣ) ≃* C,
        ∀ a b, GeneralLinearGroup.det (torus (es (a, b))) = a * b) ∨
      (∃ en : Eˣ ≃* C,
        ∀ z, GeneralLinearGroup.det (torus (en z)) = Units.map (Algebra.norm k (S := E)) z))
    (spinor : D →* SquareClasses k)
    (hspinor : ∀ A, spinor (pi4 (simultaneous A)) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det A))
    (hfirstS : ∀ A, spinor (pi4 (first A)) = 1)
    (hnonabelian : ∃ a b : spinor.ker, a * b ≠ b * a)
    (hphi : orderOf phi = f) (tauC : MulAut C)
    (heFirst : ∀ A, phi (pi4 (first A)) = pi4 (first
      (SpecialLinearGroup.map (qFrobeniusEquiv F k).toRingHom A)))
    (heSim : ∀ A, phi (pi4 (simultaneous A)) = pi4 (simultaneous
      (GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom A)))
    (heTorus : ∀ z, GeneralLinearGroup.map (qFrobeniusEquiv F k).toRingHom (torus z) = torus (tauC z))
    (epsilonQ : D ⧸ spinor.ker →* ℂˣ)
    (hindex : Nat.card (D ⧸ spinor.ker) = 2) (hepsilonQ : epsilonQ ≠ 1)
    (J : Bool → Label → Irr D) (hJ : Function.Injective (J false))
    (classOf : Irr D → Param) (parameters : Bool → Param)
    (hclass : ∀ b i, classOf (J b i) = parameters b)
    (hparam : parameters false ≠ parameters true)
    (htwist : ∀ i, (J false i).twist (epsilonQ.comp (QuotientGroup.mk' spinor.ker)) = J true i)
    (piN : N →* spinor.ker) (hpiN : Function.Surjective piN)
    (ZN : Subgroup N) (hZN : ZN ≤ piN.ker)
    (EN : Set (Irr N))
    (hsource : ∀ chi : Irr N, chi ∈ EN ↔
      ∃ i : Label, Irr.LiesAbove (spinor.ker.subtype.comp piN) chi (J false i))
    [(embedded (Subgroup.zpowers phi).subtype spinor.ker).Normal]
    (block : GL (Fin 3) k →* D)
    (hblockSpinor : ∀ g, spinor (block g) = QuotientGroup.mk'
      (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g))
    (hTB : OddOrthogonalSpinorTorusR34.torus block ≤ Borel)
    (pChar : ℕ) [CharP k pChar] (hpChar : Odd pChar)
    (negativeRoot : Multiplicative k →* D) (entry : D → k)
    (hBentry : ∀ b ∈ Borel, entry b = 0)
    (hrootentry : entry (negativeRoot (Multiplicative.ofAdd (1 : k))) = 1)
    (act : Ambient phi ≃* (⊤ : Subgroup (MulAut N)))
    (hS : (embedded (Subgroup.zpowers phi).subtype spinor.ker).map act.toMonoidHom =
      innerSubgroup (⊤ : Subgroup (MulAut N)) (fun n => Subgroup.mem_top (MulAut.conj n)))
    (hinner : ∀ n : N,
      act.symm (innerMap (⊤ : Subgroup (MulAut N)) (fun n => Subgroup.mem_top (MulAut.conj n)) n) =
        SemidirectProduct.inl ((piN n : spinor.ker) : D))
    (hPrincipal : ∀ i : Fin 2 × Fin 5, ∃ map : IntertwiningMap
      (J false (principalLabel i)).realization.representation (original Borel betaB), map ≠ 0)
    (P L U : Subgroup D) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : D) = l * u)
    [(U.subgroupOf P).Normal]
    (hP : P.map phi.toMonoidHom = P) (hL : L.map phi.toMonoidHom = L)
    (hU : U.map phi.toMonoidHom = U)
    (piL : L →* H) (psi : MulAut H)
    (hpiL : ∀ l, piL (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l) = psi (piL l))
    (horder : orderOf psi = orderOf phi)
    (tau5 : Irr H)
    (epsilonL : L →* ℂˣ)
    (hepsilonL : ∀ l, epsilonL (CyclicLiftInflatedSourceR14.lowerAction
      phi L 1 hL (Subgroup.one_mem _) l) = epsilonL l)
    (hratL : ∀ l, ∃ c : ℚ, (epsilonL l : ℂ) = (c : ℂ))
    (Tdual CanonicalLabel : Type) [Group Tdual] (sdual : Tdual) (hsdual : orderOf sdual = 2)
    (JD : B3ConnectedOriginalJordanR50.Source (I := CanonicalLabel) sdual phi)
    (hJDocc : ∀ i : Label, ∃ c : CanonicalLabel, JD.character c = J false i)
    (tD : D) (htD : tD ^ 2 = 1) (hneD : tD ≠ 1)
    (hHC : ∀ i, characterInnerProduct (J false (cuspidalLabel i) : D → ℂ)
      (inducedCharacterFunction P (fun p =>
        (epsilonL (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p) : ℂ) *
          tau5 (piL (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p)))) = 1)
    (hBrauer : ∀ (A : Type) [Group A] [Finite A], BrauerRealisationInput A)
    {I5 X5 Y5 : Type*} [Fintype I5]
  [AddCommGroup X5] [Module ℚ X5] [AddCommGroup Y5] [Module ℚ Y5]
  {P5 : RootPairing I5 ℚ X5 Y5} [P5.IsCrystallographic] [P5.IsReduced]
  {b5 : P5.Base} {B5 : BNSubgroups H} (C5 : RootCoordinates P5 b5 B5)
  {p5 : ℕ} (hstruct5 : StructuralDomain C5 p5)
  (hroot5 : RootTransporterSignature C5 p5) (hlevi5 : StandardLeviSignature C5 p5)
  (hconnected5 : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C5 hstruct5 hroot5 hlevi5)
  (hproduct5 : ReducedWordProductSignature C5 p5) (htwo5 : FixedBaseTwoSignature C5 p5)
  (hunramified5 : FixedBaseUnramifiedSignature C5 p5) (hequal5 : FixedBaseEqualDegreeSignature C5 p5)
  (hG15 : ReducedGeometrySignature C5 p5) (hG25 : AdditiveGeometrySignature C5 p5)
  {k5 : Type*} [Field k5] [Fintype k5] {pin5 : SplitFieldPinning C5 k5}
  (F5 : FieldAction C5 pin5) (hPsi5 : F5.phi = psi)
  (J5 : Finset I5) (hJ5 : J5 ⊆ b5.support) {d5 : ℕ}
  (rho5 : Representation ℂ (C5.levi J5) (Fin d5 → ℂ))
  (hirr5 : IsIrreducible rho5) (hcusp5 : Cuspidal C5 J5 rho5)
  (hchi5 : tau5.field = ⊥) (hinv5 : ∀ g, tau5 (F5.phi g) = tau5 g)
  (hocc5 : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C5.parabolic b5 J5))
    (standardInflated C5 (standardGeometry C5 (original_geometry C5 hstruct5 hroot5 hlevi5))
      J5 hJ5 rho5)).character (tau5 : H → ℂ) ≠ 0)
  (K5 : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K5]
  (hK45 : K5 = cyclotomicField 4)
  (hlambdaK5 : (sourceCharacter C5 J5 rho5 hirr5).field ≤ K5)
  (hK5 : K5 ≤ cyclotomicClosure) (hI5 : Complex.I ∈ K5)
  (hcompletion5 : ∀ alpha : cyclotomicClosureˣ,
    FinitePlaceGalois.CompletionInput (baseField F5.phi K5 hK5 hI5 alpha)
      (coefficientField F5.phi K5 hK5 hI5 alpha))
  (UG5 : Set (Irr H)) (omegaG5 : UG5 → ℂ)

  {Hadj : Type*} [Group Hadj] [Finite Hadj] (pi5 : C5.levi J5 →* Hadj) (psi5 : MulAut Hadj)
  (thetaH5 : Irr Hadj)
  (hquot5 : OriginalAdjointQuotientInputR29.Input F5.phi (C5.levi J5) (F5.levi_map J5)
    pi5 psi5 (sourceCharacter C5 J5 rho5 hirr5) thetaH5)
  (bLambda5 : (sourceCharacter C5 J5 rho5 hirr5).fieldˣ)
  (q05 : K5ˣ) (hq5 : (q05 : K5) = (p5 : K5) ^ f) (a5 : ℤ)
  (xi5 : ℂ) (hsign5 : xi5 = 1 ∨ xi5 = -1)
  (hfull5 : (((bLambda5 : (sourceCharacter C5 J5 rho5 hirr5).field) : ℂ)) =
    xi5 * ((q05 : K5) : ℂ) ^ a5)
  (hFrob5 : OriginalHarishChandraFrobeniusRootInputR29.Input C5
    (standardGeometry C5 (original_geometry C5 hstruct5 hroot5 hlevi5)) J5 hJ5 rho5 hirr5 hcusp5
    UG5 omegaG5 xi5)

    (uniformD5 : ∀ (alpha : cyclotomicClosureˣ) (v : Places F5.phi K5 hK5 hI5 alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p5 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data
        (v.adicCompletion (baseField F5.phi K5 hK5 hI5 alpha)) Hadj psi5 f
        (Units.map (localBaseEmbedding F5.phi K5 hK5 hI5 alpha v).toMonoidHom (Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK5))) bLambda5))
        (Units.map (localBaseEmbedding F5.phi K5 hK5 hI5 alpha v).toMonoidHom q05)
        (OriginalAdjointLocalValuesR29.localValues F5.phi (C5.levi J5) (F5.levi_map J5)
          pi5 psi5 (sourceCharacter C5 J5 rho5 hirr5) thetaH5 hquot5 K5 hlambdaK5
          (localBaseEmbedding F5.phi K5 hK5 hI5 alpha v)))
    (uniformCompare5 : ∀ (alpha : cyclotomicClosureˣ) (v : Places F5.phi K5 hK5 hI5 alpha),
      ¬v.asIdeal.LiesOver (Ideal.span {(p5 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (originalModels F5.phi K5 hK5 hI5 alpha (hcompletion5 alpha) v).closure),
      (∀ x : coefficientField F5.phi K5 hK5 hI5 alpha, j (IntermediateField.inclusion
        (finiteAmbient F5.phi K5 hK5 hI5 alpha).toAmbient.field_le_closure x) =
          (originalModels F5.phi K5 hK5 hI5 alpha (hcompletion5 alpha) v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (carrier F5.phi (C5.levi J5) 1)
        (originalModels F5.phi K5 hK5 hI5 alpha (hcompletion5 alpha) v).closure j) :
    ∃ theta : Label → OrdinaryIrreducibleCharacter N,
      (∀ i n, (theta i).character n = J false i (piN n)) ∧
      Function.Injective (fun i => Irr.ofOrdinary (theta i)) ∧
      EN = Set.range (fun i => Irr.ofOrdinary (theta i)) ∧
      Nat.card EN = 12 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (principalLabel i)))) = 10 ∧
      Nat.card (Set.range (fun i => Irr.ofOrdinary (theta (cuspidalLabel i)))) = 2 ∧
      (∀ chi : Irr N, chi ∈ EN → ∀ z, z ∈ ZN → chi z = chi 1) ∧
      ∀ chi : Irr N, chi ∈ EN →
        ∃ i : Label, chi = Irr.ofOrdinary (theta i) ∧
          ∃ Q : CyclotomicMatchedPairRealization N chi.realization (⊤ : Subgroup (MulAut N)),
            Q.pair.alpha.field = (match i.2 with
              | none => cyclotomicField 4
              | some _ => ⊥) ∧ Q.pair.alpha.degree = 1 := by
  classical
  have horder5 : orderOf F5.phi = f := by rw [hPsi5, horder, hphi]
  subst psi
  obtain ⟨alpha, hchoice, Z, hZn, hreturns⟩ :=
    OddOrthogonalHCUpperR34.nontoral_from_original
      (C := C5) (hstruct := hstruct5) (hroot := hroot5) (hlevi := hlevi5)
      (hconnected := hconnected5) (hproduct := hproduct5) (htwo := htwo5)
      (hunramified := hunramified5) (hequal := hequal5) (hG1 := hG15) (hG2 := hG25)
      (F := F5) (f := f) (hf := hf) (horder := horder5)
      (J := J5) (hJ := hJ5) (rho := rho5) (hirr := hirr5) (hcusp := hcusp5)
      (hA := hBrauer _) (hHP := hBrauer _) (hHL := hBrauer _)
      (rhoD := tau5) (hchi := hchi5) (hinv := hinv5) (hocc := hocc5)
      (K := K5) (hlambdaK := hlambdaK5) (hK := hK5) (hI := hI5)
      (hcompletion := hcompletion5) (UG := UG5) (omegaG := omegaG5)
      (hNL := hBrauer _)
      (hQL := by
        letI := lowerNormal F5.phi (C5.levi J5) 1 (F5.levi_map J5)
          (Subgroup.one_mem _)
        exact hBrauer _)
      (pi := pi5) (psi := psi5)
      (thetaH := thetaH5) (hquot := hquot5) (bLambda := bLambda5)
      (q0 := q05) (hq := hq5) (a := a5) (xi := xi5) (hsign := hsign5)
      (hfull := hfull5) (hFrob := hFrob5) uniformD5 uniformCompare5
  have hreturns4 (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma) :
      ∃ nu : Ambient F5.phi ⧸ normal F5.phi →* ℂˣ,
        Irr.galoisConjugate (hBrauer (Ambient F5.phi)) sigma Z =
          Z.twist (nu.comp (QuotientGroup.mk' (normal F5.phi))) ∧
        nu (generator F5.phi) = CyclotomicKummerCocycle.complexRatio alpha sigma := by
    have hfixK : FixesFieldInCyclotomicClosure K5 sigma := by
      simpa only [hK45] using hfix
    let t : (IntermediateField.restrict hK5).fixingSubgroup :=
      ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
        ((fixesFieldInCyclotomicClosure_iff hK5 sigma).mp hfixK)⟩
    exact hreturns t
  exact B3ConnectedOriginalFamilyCanonicalMatchedR50.original_family_matched
    (Borel := Borel)
    (betaB := betaB)
    (hbetaQ := hbetaQ)
    (Kcoeff := Kcoeff)
    (CM := CM)
    (qParam := qParam)
    (hCMleft := hCMleft)
    (hCMright := hCMright)
    (hCMcross := hCMcross)
    (TK := TK)
    (Phi := Phi)
    (Avg := Avg)
    (rep := rep)
    (coeff := coeff)
    (hCoeffAvg := hCoeffAvg)
    (hComplexAvg := hComplexAvg)
    (phi := phi)
    (hBorel := hBorel)
    (hbetaField := hbetaField)
    (hAvg := hAvg)
    (hRep := hRep)
    (hBasis := hBasis)
    (hAbsolute := hAbsolute)
    (hqParam := hqParam)
    (hKcoeff := hKcoeff)
    (ek := ek)
    (f := f)
    (hf := hf)
    (hcard := hcard)
    (h2k := h2k)
    (p0 := p0)
    (p1 := p1)
    (hne := hne)
    (rho := rho)
    (hrho := hrho)
    (pi4 := pi4)
    (first := first)
    (simultaneous := simultaneous)
    (hfirst := hfirst)
    (hsim := hsim)
    (hker := hker)
    (torus := torus)
    (htoruscoord := htoruscoord)
    (hcases := hcases)
    (spinor := spinor)
    (hspinor := hspinor)
    (hfirstS := hfirstS)
    (hnonabelian := hnonabelian)
    (hphi := hphi)
    (tauC := tauC)
    (heFirst := heFirst)
    (heSim := heSim)
    (heTorus := heTorus)
    (epsilonQ := epsilonQ)
    (hindex := hindex)
    (hepsilonQ := hepsilonQ)
    (J := J)
    (hJ := hJ)
    (classOf := classOf)
    (parameters := parameters)
    (hclass := hclass)
    (hparam := hparam)
    (htwist := htwist)
    (piN := piN)
    (hpiN := hpiN)
    (ZN := ZN)
    (hZN := hZN)
    (EN := EN)
    (hsource := hsource)
    (block := block)
    (hblockSpinor := hblockSpinor)
    (hTB := hTB)
    (pChar := pChar)
    (hpChar := hpChar)
    (negativeRoot := negativeRoot)
    (entry := entry)
    (hBentry := hBentry)
    (hrootentry := hrootentry)
    (act := act)
    (hS := hS)
    (hinner := hinner)
    (hPrincipal := hPrincipal)
    (P := P)
    (L := L)
    (U := U)
    (hLP := hLP)
    (hUP := hUP)
    (hdis := hdis)
    (hfactor := hfactor)
    (hP := hP)
    (hL := hL)
    (hU := hU)
    (piL := piL)
    (psi := F5.phi)
    (hpiL := hpiL)
    (horder := horder)
    (Z := fun _ => Z)
    (tau := fun _ => tau5)
    (hZn := fun _ => hZn)
    (epsilonL := epsilonL)
    (hepsilonL := hepsilonL)
    (hratL := hratL)
    (Tdual := Tdual)
    (CanonicalLabel := CanonicalLabel)
    (sdual := sdual)
    (hsdual := hsdual)
    (JD := JD)
    (hJDocc := hJDocc)
    (tD := tD)
    (htD := htD)
    (hneD := hneD)
    (hHC := hHC)
    (hBrauer := hBrauer)
    (alpha := fun _ => alpha)
    (hchoice := fun _ => hchoice)
    (hreturns := fun _ => hreturns4)

end Feit.B3ConnectedFromRankTwoSourceR54
