import Feit.AxiomGate
import Feit.OddDOriginalY0SameChiRegularFactorsR69

/-! Fresh SAME-g/chi/beta audit, extending the independently reviewed R67
audit with two derived premises,15 original basis inputs and actual I<=chi
stabilizer. The old actor mathematics was never accepted. Whole expected TYPE,
SAME selected result and all3 cached TYPE/universe gates are mandatory.
Raw occurrence is a necessary control, not semantic relevance certification. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

open scoped Classical BigOperators Matrix
open Polynomial Module
namespace Feit.Resume69OddDOriginalY0SameChiRegularFactorsOwnR69
open OddDOriginalY0NaturalCoverPairingR67
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open SelectorStabilizerGeometryR2 OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalGroupR67
open OddDOriginalOrthogonalOddChainsR58 CenteredJordanSumR2 CenteredStringHermitianR2
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59


local macro "cachedFixedEquiv" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.fixedEquiv)).raw⟩

local macro "cachedRationalChart" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.rationalChart)).raw⟩

local macro "cachedTwoNonzero" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.two_ne_zero_of_primitive_eight)).raw⟩

private def expectedSelectedExtension : Prop :=
  ∀
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    (rho : Irr G) (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho)
    (U0 : Subgroup N) (theta0 : Irr U0) (p : ℕ)
    (I : Subgroup (MulAut N))
    (hI : I ≤ SelectorStabilizerGeometryR2.automorphisms chi)
    (hrhoBase : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U0 theta0) = 1)
    (hFactor : ∀ alpha : MulAut N, ∃ aReg : G,
      ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0,
        alpha = MulAut.conjNormal aReg * (bPair : MulAut N))
    (hSelected :
    ∃ g : G,
      let Ug := U0.map (MulAut.conjNormal g).toMonoidHom
      let thetag := conjugatedTheta (MulAut.conjNormal g) U0 theta0
      Module.finrank ℂ (space chi.realization.representation Ug thetag) = 1 ∧
      Representation.IsIrreducible
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag) ∧
      ∃ beta : Irr (originalLower Ug thetag),
        originalLower Ug thetag < ⊤ ∧ thetag.degree = 1 ∧
        thetag.field = cyclotomicField p ∧
        (∀ m, beta m =
          (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag).character m) ∧
        beta.degree = 1 ∧
        characterInnerProduct (beta : originalLower Ug thetag → ℂ) (fun m => chi m.val) = 1 ∧
        chi.field ≤ cyclotomicField p ∧ beta.field = chi.field ⊔ cyclotomicField p ∧
        beta.field = cyclotomicField p),
    ∃ g : G,
      let Ug := U0.map (MulAut.conjNormal g).toMonoidHom
      let thetag := conjugatedTheta (MulAut.conjNormal g) U0 theta0
      Module.finrank ℂ (space chi.realization.representation Ug thetag) = 1 ∧
      Representation.IsIrreducible
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag) ∧
      ∃ beta : Irr (originalLower Ug thetag),
        originalLower Ug thetag < ⊤ ∧ thetag.degree = 1 ∧
        thetag.field = cyclotomicField p ∧
        (∀ m, beta m =
          (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag).character m) ∧
        beta.degree = 1 ∧
        characterInnerProduct (beta : originalLower Ug thetag → ℂ) (fun m => chi m.val) = 1 ∧
        chi.field ≤ cyclotomicField p ∧ beta.field = chi.field ⊔ cyclotomicField p ∧
        beta.field = cyclotomicField p ∧
        (∀ alpha : I, ∃ aReg : G,
          ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer Ug thetag,
            (alpha : MulAut N) = MulAut.conjNormal (H := N) aReg * (bPair : MulAut N) ∧
            Irr.automorphism (MulAut.conjNormal aReg) chi = chi ∧
            Irr.automorphism (bPair : MulAut N) chi = chi)

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0SameChiRegularFactorsR69
    let declaration := Lean.mkPrivateNameCore ns (ns ++ `extend_same_selected_regular_factors)
    let actual ← getConstInfo declaration
    let some actualValue := actual.value? (allowOpaque := true)
      | throwError "Missing selected-extension proof value"
    let expected ← getConstInfo ``expectedSelectedExtension
    let some expectedType := expected.value? (allowOpaque := true)
      | throwError "Missing complete selected-extension contract"
    unless actual.levelParams.isEmpty && expected.levelParams.isEmpty do
      throwError "Selected-extension contract must use the original Type0 finite groups"
    unless !expectedType.hasSorry && !expectedType.hasSyntheticSorry &&
        !expectedType.hasMVar && !expectedType.hasFVar do
      throwError "Expected selected-extension TYPE contains a placeholder or free variable"
    unless ← isDefEq actual.type expectedType do
      throwError "Selected-extension TYPE differs from complete SAME-witness contract"
    unless !actual.type.hasSorry && !actual.type.hasSyntheticSorry &&
        !actual.type.hasMVar && !actual.type.hasFVar &&
        !actualValue.hasSorry && !actualValue.hasSyntheticSorry &&
        !actualValue.hasMVar && !actualValue.hasFVar do
      throwError "Selected-extension stored TYPE or VALUE has a placeholder/free variable"
    logInfo m!"FEIT_SELECTED_EXTENSION_EXPECTED_TYPE {expectedType}"
    logInfo m!"FEIT_SELECTED_EXTENSION_EXACT_TYPE_PASS {declaration}"
    let axioms ← Lean.collectAxioms declaration
    logInfo m!"FEIT_SELECTED_EXTENSION_AXIOMS {axioms}"

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
noncomputable local instance : Fintype Classes := Fintype.ofFinite Classes

private def expectedMain
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (I : Subgroup (MulAut N))
    (hI : I ≤ SelectorStabilizerGeometryR2.automorphisms chi)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (reflection : D) (cParam : ℕ)
    (hk2 : k ^ 2 = 1)
    (hs4 : sDual ^ 4 = 1) (hs2 : cParam = 0 → sDual ^ 2 = 1)
    (p : ℕ) [Fact p.Prime] (rankS : ℕ)
    {KCharge : Type*} [Field KCharge] [ExpChar KCharge p]
    (fCharge : ℕ) (zetaCharge : KCharge)
    (hPrimitiveCharge : IsPrimitiveRoot zetaCharge 8) (hOddCharge : Odd (p ^ fCharge))
    {ACharge : Type*} [Ring ACharge] [Algebra KCharge ACharge]
    {HCharge : Type} [Group HCharge]
    (cliffCharge : HCharge →* ACharge) (hFaithfulCharge : Function.Injective cliffCharge)
    (zDualCharge : Subgroup.center HCharge) (hzDualCharge : zDualCharge ^ 2 = 1)
    (hScalarCharge : cliffCharge (zDualCharge : HCharge) = -1)
    (bCharge : HCharge) (uPlusCharge uZeroCharge : ACharge)
    (hLiftCharge : cliffCharge bCharge = uPlusCharge * uZeroCharge)
    (hPlusSquareCharge : uPlusCharge * uPlusCharge = 1)
    (hZeroSquareCharge : uZeroCharge * uZeroCharge = 1)
    (hPlusZeroCharge : uPlusCharge * uZeroCharge = -(uZeroCharge * uPlusCharge))
    (scalarFCharge : HCharge →* HCharge) (PhiCharge : ACharge →+* ACharge)
    (hIntertwineCharge : ∀ h : HCharge, cliffCharge (scalarFCharge h) = PhiCharge (cliffCharge h))
    (hCoefficientsCharge : ∀ t : KCharge,
      PhiCharge (algebraMap KCharge ACharge t) =
        algebraMap KCharge ACharge (iterateFrobenius KCharge p fCharge t))
    (hFPlusCharge : PhiCharge uPlusCharge = uPlusCharge)
    (hFZeroCharge : PhiCharge uZeroCharge = uZeroCharge)
    (TCharge : HCharge) (tailCharge : List ACharge)
    (hLiteralTCharge : cliffCharge TCharge = uZeroCharge * tailCharge.prod)
    (hPlusTailCharge : ∀ v ∈ tailCharge, uPlusCharge * v = -(v * uPlusCharge))
    (hZeroTailCharge : ∀ v ∈ tailCharge, uZeroCharge * v = -(v * uZeroCharge))
    (hFTailCharge : ∀ v ∈ tailCharge, PhiCharge v = v)
    (ECharge JCharge : Fin cParam → ACharge) (planeFactorsCharge : Fin cParam → HCharge)
    (hLiteralFactorsCharge : ∀ j : Fin cParam,
      cliffCharge (planeFactorsCharge j) = algebraMap KCharge ACharge
        ((zetaCharge + zetaCharge⁻¹)⁻¹) * (1 + ECharge j * JCharge j))
    (hPlusECharge : ∀ j : Fin cParam, uPlusCharge * ECharge j = -(ECharge j * uPlusCharge))
    (hZeroECharge : ∀ j : Fin cParam, uZeroCharge * ECharge j = -(ECharge j * uZeroCharge))
    (hPlusJCharge : ∀ j : Fin cParam, uPlusCharge * JCharge j = -(JCharge j * uPlusCharge))
    (hZeroJCharge : ∀ j : Fin cParam, uZeroCharge * JCharge j = -(JCharge j * uZeroCharge))
    (hFECharge : ∀ j : Fin cParam, PhiCharge (ECharge j) = ECharge j)
    (hFJCharge : ∀ j : Fin cParam, PhiCharge (JCharge j) = JCharge j)
    (xCharge : ℕ)
    (piSCCharge : HCharge →* D)
    (hPiScalarCharge : piSCCharge (zDualCharge : HCharge) = 1)
    (FqBarCharge : D →* D)
    (hCoverSquareCharge : ∀ h : HCharge,
      piSCCharge (scalarFCharge h) = FqBarCharge (piSCCharge h))
    (hActualFCharge : F =
      ((MulAut.conj (piSCCharge bCharge)) ^ xCharge).toMonoidHom.comp
        (((MulAut.conj (piSCCharge bCharge)) ^
          ((rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp FqBarCharge))
    (MCharge : Fin (2 * rankS ^ 2) → ACharge)
    (firstCharge : Fin (2 * rankS ^ 2))
    (hZeroMCharge : uZeroCharge = MCharge firstCharge)
    (hMWordCharge : (List.ofFn MCharge).prod = uZeroCharge * tailCharge.prod)
    (hMSquareCharge : ∀ i, MCharge i * MCharge i = 1)
    (hESquareCharge : ∀ i, ECharge i * ECharge i = 1)
    (hJSquareCharge : ∀ i, JCharge i * JCharge i = 1)
    (hMMCharge : ∀ i j, i ≠ j → MCharge i * MCharge j = -(MCharge j * MCharge i))
    (hEECharge : ∀ i j, i ≠ j → ECharge i * ECharge j = -(ECharge j * ECharge i))
    (hJJCharge : ∀ i j, i ≠ j → JCharge i * JCharge j = -(JCharge j * JCharge i))
    (hEJCharge : ∀ i j, ECharge i * JCharge j = -(JCharge j * ECharge i))
    (hMECharge : ∀ i j, MCharge i * ECharge j = -(ECharge j * MCharge i))
    (hMJCharge : ∀ i j, MCharge i * JCharge j = -(JCharge j * MCharge i))
    (hPlusMCharge : ∀ i, uPlusCharge * MCharge i = -(MCharge i * uPlusCharge))
    (bPrimeCharge : HCharge)
    (hPrimeCharge : cliffCharge bPrimeCharge =
      uPlusCharge ^ (cParam % 2) * (List.ofFn JCharge).prod)
    (hReflectionCharge : reflection = piSCCharge bPrimeCharge)
    (pairCharge : Subgroup.center HCharge →* (Subgroup.center N →* ℂˣ))
    (hDualityCharge : ∀ z : Subgroup.center HCharge,
      (z : HCharge) =
        (((MulAut.conj bCharge) ^ (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp scalarFCharge)
          (TCharge * (List.ofFn planeFactorsCharge).prod) * (TCharge * (List.ofFn planeFactorsCharge).prod)⁻¹ →
      chi.realization.centralCharacter = pairCharge z)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {LabelO LabelJ HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : LabelO → Irr HO) (typeA : LabelJ → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : LabelO → LabelO) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : LabelJ → LabelJ) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : LabelO) (staircase : LabelJ)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → LabelO → LabelO)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → LabelJ → LabelJ)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : LabelO) (j : LabelJ),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : LabelO × LabelO × LabelJ,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → LabelO × LabelO × LabelJ → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (rClass : Classes → G) (hr : ∀ cl, ConjClasses.mk (rClass cl) = cl.val)
    (Ac : Classes → Type) [∀ cl, Group (Ac cl)]
    (pc : ∀ cl, Multiplicative (evenSigns rankS) →* Ac cl)
    (Fc : ∀ cl, Ac cl →* Ac cl)
    (hc : ∀ cl, OriginalComponentInput (pc cl) (Fc cl))
    (c0 : Classes) (Drho : ℚ[X]) (Gamma : Classes → G → ℂ) (Y : Classes → ℂ)
    (hTaylor : characterInnerProduct
      (fun x => ∑ cl : Classes, (((Fc cl).eqLocus (MonoidHom.id (Ac cl))).index : ℂ) *
        star (Y cl) * Gamma cl x) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
    (hY : ∀ cl, Y cl = 1)
    (U : Classes → Subgroup G) (theta : ∀ cl, Irr (U cl))
    (ell : ∀ cl, U cl →* ℂˣ) (hTheta : ∀ cl x, theta cl x = (ell cl x : ℂ))
    (opp : Classes ≃ Classes)
    (hGGGR : ∀ cl, Gamma (opp cl) = inducedCharacterFunction (U cl) (theta cl))
    (hs : 2 ≤ rankS)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {factorsG factorsH c1 c2 num den : List (ℕ × ℚ)} {hookA : ℕ}
    (hCusp1 : OriginalCuspInput rankS 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput rankS 1 D2 O2 c2)
    (hHook : OriginalHookInput DA hookA num den)
    (hg : ValidFactors factorsG) (hh : ValidFactors factorsH)
    (hOG : OG = unitProduct factorsG) (hOH : OH = unitProduct factorsH)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (hUN : ∀ cl, U cl ≤ N) (hchi : Irr.LiesAbove N.subtype chi rho)
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X : Classes → Matrix (Fin dim) (Fin dim) Fq)
    (hTrace : ∀ cl (x : U cl), (ell cl x : ℂ) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val)))))
    {VDual VPrimal : Type*}
    [AddCommGroup VDual] [Module KCharge VDual] [FiniteDimensional KCharge VDual]
    [AddCommGroup VPrimal] [Module KCharge VPrimal] [FiniteDimensional KCharge VPrimal]
    (QDual : QuadraticForm KCharge VDual) (QPrimal : QuadraticForm KCharge VPrimal)
    (BDual : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VDual)
    (BPrimal : Basis (Fin (2 * rankS ^ 2 + cParam) ⊕ Fin (2 * rankS ^ 2 + cParam)) KCharge VPrimal)
    (SODual : Subgroup (VDual ≃ₗ[KCharge] VDual))
    (SOPrimal : Subgroup (VPrimal ≃ₗ[KCharge] VPrimal))
    (dualCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QDual BDual SODual cliffCharge)
    (toOriginalDual : SODual →* D)
    (hNaturalDualSquare : toOriginalDual.comp dualCover.natural = piSCCharge)
    {HPrimal : Type} {APrimal : Type*} [Group HPrimal] [Ring APrimal] [Algebra KCharge APrimal]
    (cliffPrimal : HPrimal →* APrimal) (hCliffPrimal : Function.Injective cliffPrimal)
    (primalCover : NaturalCoverInput (2 * rankS ^ 2 + cParam) QPrimal BPrimal SOPrimal cliffPrimal)
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
    (EPrimal : Basis (Fin (2 * (2 * rankS ^ 2 + cParam))) KCharge VPrimal)
    (hPrimalUnit : ∀ i, QPrimal (EPrimal i) = 1)
    (hPrimalOrthogonal : ∀ i j, i ≠ j → QPrimal (EPrimal i + EPrimal j) = 2)
    (volumeCoeff : KChargeˣ)
    (hPrimalVolume : cliffPrimal (iN (omega : N)) =
      algebraMap KCharge APrimal (volumeCoeff : KCharge) *
        (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
    (scalarInclusion : Fq →+* KCharge)
    (BTrace : Basis (Fin dim) KCharge VPrimal)
    (hNaturalTrace : ∀ (n : N) (j : Fin dim), (primalCover.natural (iN n)).val (BTrace j) =
      ∑ i : Fin dim, scalarInclusion ((pi n).val i j) • BTrace i)
    (FZCharge : Subgroup.center HCharge →* Subgroup.center HCharge)
    (hCentralFrobenius : ∀ z : Subgroup.center HCharge, (FZCharge z : HCharge) =
      (((MulAut.conj bCharge) ^
        (xCharge + (rankS ^ 2) * (((p ^ fCharge - 1) / 2) % 2))).toMonoidHom.comp
          scalarFCharge) (z : HCharge))
    (rootFDual rootFPrimal : doubledWeights (2 * rankS ^ 2 + cParam) →+
      doubledWeights (2 * rankS ^ 2 + cParam))
    (hRootFDual : ∀ a : doubledWeights (2 * rankS ^ 2 + cParam),
      FZCharge (dualCover.centreEval (Multiplicative.ofAdd a)) =
        dualCover.centreEval (Multiplicative.ofAdd (rootFDual a)))
    (hRootFPrimal : ∀ b : doubledWeights (2 * rankS ^ 2 + cParam),
      FPrimal (primalCover.centreEval (Multiplicative.ofAdd b) : HPrimal) =
        (primalCover.centreEval (Multiplicative.ofAdd (rootFPrimal b)) : HPrimal))
    (hRootFAdjoint : ∀ a b : doubledWeights (2 * rankS ^ 2 + cParam),
      (∑ i, (rootFDual a).val i * b.val i) = ∑ i, a.val i * (rootFPrimal b).val i)
    (finitePair : chargeQuotient FZCharge →* (Subgroup.center N →* ℂˣ))
    (hPairDescent : pairCharge = finitePair.comp (chargeMap FZCharge))
    (hCanonicalPairing : ∀ (a b : doubledWeights (2 * rankS ^ 2 + cParam))
      (z : Subgroup.center N),
      iNZ z = primalCover.centreEval (Multiplicative.ofAdd b) →
      (finitePair (chargeMap FZCharge
          (dualCover.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((∑ i, a.val i * b.val i : ℤ) : ℂ) / 4)))
    (BNat : Basis (OddDOriginalY0OrderedSpinProjectionR69.Index rankS cParam) KCharge VDual)
    (hNatSquare : ∀ i, dualCover.iota (BNat i) * dualCover.iota (BNat i) = 1)
    (hNatAnti : ∀ i j, i ≠ j → dualCover.iota (BNat i) * dualCover.iota (BNat j) =
      -(dualCover.iota (BNat j) * dualCover.iota (BNat i)))
    (reflectionNat : OddDOriginalY0OrderedSpinProjectionR69.Index rankS cParam → VDual ≃ₗ[KCharge] VDual)
    (hReflectionNat : ∀ i j, reflectionNat i (BNat j) =
      ((-1 : KCharge) ^ (if i = j then 1 else 0)) • BNat j)
    (hEvenWordNat : ∀ word : List (OddDOriginalY0OrderedSpinProjectionR69.Index rankS cParam), ∀ h : HCharge,
      Even word.length → cliffCharge h = (word.map (fun i => dualCover.iota (BNat i))).prod →
      (dualCover.natural h).val = (word.map reflectionNat).prod)
    (hMNat : ∀ i, MCharge i = dualCover.iota (BNat (.inl (i, true))))
    (hENat : ∀ j, ECharge j = dualCover.iota (BNat (.inr (j, false))))
    (hJNat : ∀ j, JCharge j = dualCover.iota (BNat (.inr (j, true))))
    (tNat : SODual)
    (hNatPlus : ∀ i, tNat.val (BNat (.inl (i, false))) = BNat (.inl (i, false)))
    (hNatMinus : ∀ i, tNat.val (BNat (.inl (i, true))) = -BNat (.inl (i, true)))
    (hNatE : ∀ j, tNat.val (BNat (.inr (j, false))) = -BNat (.inr (j, true)))
    (hNatJ : ∀ j, tNat.val (BNat (.inr (j, true))) = BNat (.inr (j, false)))
    (hNatParameter : toOriginalDual tNat = sDual) : Prop :=
    let hClass := OddDOriginalY0CommonClassR66.original_y0_common_supported_class
      (G := G) (rho := rho) (O := Classes) (r := rClass) (hr := hr)
      (s := rankS) (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc)
      (c0 := c0) (Drho := Drho) (Gamma := Gamma) (Y := Y)
      (hTaylor := hTaylor) (hY := hY) (U := U) (theta := theta)
      (ell := ell) (hTheta := hTheta) (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
    let chosen : Classes := Classical.choose hClass
    let U0 : Subgroup N := (U chosen).subgroupOf N
    let theta0 : Irr U0 := thetaInSubgroup N (U chosen) (hUN chosen) (theta chosen)
    let eN : N ≃* fixedSpin FPrimal := cachedFixedEquiv iN hInjectiveN FPrimal hFixedPointsN
    ∀ [Algebra Fq KCharge] [Algebra.IsAlgebraic Fq KCharge]
      (hScalarAlgebra : algebraMap Fq KCharge = scalarInclusion)
      [Group.IsPerfect N] [IsSimpleGroup (N ⧸ Subgroup.center N)]
      {JChain : Type*} [Fintype JChain] [DecidableEq JChain]
      (lengths : JChain → ℕ) (coeff : JChain → Fq)
      (hcoeff : ∀ j, coeff j ≠ 0) (hodd : ∀ j, Odd (lengths j))
      (hchainDim : ∑ j, lengths j = 2 * (2 * rankS ^ 2 + cParam))
      (hchainMult : ∀ d, (Finset.univ.filter (fun j => lengths j = d)).card ≤ 2)
      (C : (Matrix (Fin dim) (Fin dim) Fq)ˣ)
      (indexChart : Fin dim ≃ Index lengths),
    let chart := cachedRationalChart C indexChart
    let piF : fixedSpin FPrimal →* (ChainMatrix (F := Fq) lengths)ˣ :=
      (Units.map chart.toMonoidHom).comp (pi.comp eN.symm.toMonoidHom)
    let BChain : Index lengths → VPrimal := fun j =>
      ∑ i : Fin dim, scalarInclusion (C.val i (indexChart.symm j)) • BTrace i
    ∀ (Pbar Ubar : Subgroup HPrimal)
      (piK : HPrimal →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (hNaturalChain : ∀ h j, (primalCover.natural h).val (BChain j) =
        ∑ i : Index lengths, (piK h).val i j • BChain i)
      (hChainGram : ∀ v : Index lengths → KCharge,
        QPrimal (∑ i, v i • BChain i) =
          ∑ i, ∑ j, v i *
            gram lengths (fun k => scalarInclusion (coeff k)) i j * v j)
      (rootCount : ℕ) (xRoot : Fin rootCount → KCharge → HPrimal)
      (yRoot : Fin rootCount → KCharge → (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootScale : Fin rootCount → KCharge)
      (hroot : OriginalRootInput lengths coeff hcoeff hodd FPrimal Pbar Ubar
        piK piF rootCount xRoot yRoot rootScale)
      (hRadical : U0 = Ubar.comap iN)
      (hShift : chart (X chosen) = shiftOperator lengths Fq)
      (hcentre : OriginalFiniteCentreInput p FPrimal)
      [IsAlgClosed KCharge] [Algebra (ZMod p) KCharge]
      [IsScalarTower (ZMod p) Fq KCharge]
      (hpPrimal : Odd p) (hfPrimal : 0 < fCharge)
      (hCardPrimal : Nat.card Fq = p ^ fCharge)
      (TReg HStandard : Type) [CommGroup TReg] [Group HStandard]
      (sigmaPrime : KCharge ≃+* KCharge) (hSigmaPrime : ∀ x, sigmaPrime x = x ^ p)
      (phiPinned graphPinned : MulAut HStandard)
      (hPinnedCommute : Commute phiPinned graphPinned)
      (hPinnedGraphTwo : graphPinned ^ 2 = 1) (primalTwist : Bool)
      (piStandard : HStandard →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (ePin : HPrimal ≃* HStandard)
      (Cpin Qpin : (ChainMatrix (F := KCharge) lengths)ˣ)
      (Bstandard : ChainMatrix (F := KCharge) lengths)
      (hPrimeNatural : ∀ h, piStandard (phiPinned h) =
        MatrixGraphFrobeniusR3.coefficients sigmaPrime (piStandard h))
      (hGraphNatural : ∀ h, piStandard (graphPinned h) = Qpin * piStandard h * Qpin⁻¹)
      (hPinnedCover : ∀ h, piK h = Cpin⁻¹ * piStandard (ePin h) * Cpin)
      (hPinnedGram : (gram lengths coeff).map (algebraMap Fq KCharge) =
        Cpin.val.transpose * Bstandard * Cpin.val)
      (hStandardPrime : Bstandard.map sigmaPrime = Bstandard)
      (hGraphGram : Qpin.val.transpose * Bstandard * Qpin.val = Bstandard)
      (hGraphDet : Matrix.det Qpin.val = -1) (hGraphSquare : Qpin ^ 2 = 1)
      (hGraphPrime : MatrixGraphFrobeniusR3.coefficients sigmaPrime Qpin = Qpin)
      (hPinnedBasis : MatrixGraphFrobeniusR3.coefficients
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv Fq KCharge) Cpin =
          Qpin ^ primalTwist.toNat * Cpin)
      (jReg : Subgroup.center HPrimal →* TReg)
      (FTReg : TReg →* TReg)
      (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
      (hFZPrimal : ∀ z : Subgroup.center HPrimal,
        FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
      (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
      (hPinnedF : ∀ h, ePin (FPrimal h) =
        (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) (ePin h))
      (modelReg : G ≃*
        (OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius
          jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
          (MonoidHom.id ((HPrimal × TReg) ⧸
            OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)))
      (hNmodel : N = (OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin
        jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).range.comap modelReg.toMonoidHom)
      (hjReg : Function.Injective jReg)
      (hModelInclusion : ∀ n : N, (modelReg n.val).val =
        OddDOriginalBoundaryCoordinatesR57.spin jReg (iN n))
      (hNaturalKernel : ∀ h, piStandard h = 1 →
        h ∈ Subgroup.center HStandard ∧ h ^ 2 = 1)
      (hGeometricOnto : ∀ M : (ChainMatrix (F := KCharge) lengths)ˣ,
        M.val.transpose * Bstandard * M.val = Bstandard →
          Matrix.det M.val = 1 → ∃ h, piStandard h = M)
      (hLangTReg : ∀ t : TReg, ∃ b : TReg, FTReg b * b⁻¹ = t)
      (hStandardGLS : OddDOriginalRegularPairFactorizationR69.StandardAdjointAutomorphismInput
        (2 * rankS ^ 2 + cParam) p phiPinned graphPinned hPinnedCommute),
    Module.finrank ℂ (space rho.realization.representation (U chosen) (theta chosen)) = 1 ∧
    (∀ d : Classes, 0 < Module.finrank ℂ
      (space rho.realization.representation (U d) (theta d)) ↔ d = chosen) ∧
    ∃ g : G,
      let Ug := U0.map (MulAut.conjNormal g).toMonoidHom
      let thetag := conjugatedTheta (MulAut.conjNormal g) U0 theta0
      Module.finrank ℂ (space chi.realization.representation Ug thetag) = 1 ∧
      Representation.IsIrreducible
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag) ∧
      ∃ beta : Irr (originalLower Ug thetag),
        originalLower Ug thetag < ⊤ ∧ thetag.degree = 1 ∧
        thetag.field = cyclotomicField p ∧
        (∀ m, beta m =
          (SourceSelectorCoverR2.betaRepresentation chi.realization.representation Ug thetag).character m) ∧
        beta.degree = 1 ∧
        characterInnerProduct (beta : originalLower Ug thetag → ℂ) (fun m => chi m.val) = 1 ∧
        chi.field ≤ cyclotomicField p ∧ beta.field = chi.field ⊔ cyclotomicField p ∧
        beta.field = cyclotomicField p ∧
        (∀ alpha : I, ∃ aReg : G,
          ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer Ug thetag,
            (alpha : MulAut N) = MulAut.conjNormal aReg * (bPair : MulAut N) ∧
            Irr.automorphism (MulAut.conjNormal aReg) chi = chi ∧
            Irr.automorphism (bPair : MulAut N) chi = chi)

run_cmd do
  liftTermElabM do
    let actual ← getConstInfo `Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization
    let expected ← getConstInfo ``expectedMain
    let some value := expected.value? (allowOpaque := true) | throwError "Missing expected complete contract"
    let rec propositionType (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Expected outer lambda telescope exceeded512"
      | fuel+1 =>
        match e with
        | .lam n ty b bi => return .forallE n ty (← propositionType fuel b) bi
        | .mdata _ b => propositionType fuel b
        | _ => return e
    unless actual.levelParams.length == expected.levelParams.length do
      throwError "Expected independent universe count differs"
    let levels := (List.range actual.levelParams.length).map fun i => Level.param (`uSameAudit ++ Name.num .anonymous i)
    let actualType := actual.type.instantiateLevelParams actual.levelParams levels
    let expectedValue := value.instantiateLevelParams expected.levelParams levels
    let expectedType ← propositionType 512 expectedValue
    unless !expectedType.hasSorry && !expectedType.hasSyntheticSorry && !expectedType.hasMVar && !expectedType.hasFVar do
      throwError "Expected complete contract contains placeholder/free variable"
    unless ← isDefEq actualType expectedType do
      throwError "Full original domain/let/result contract differs"
    logInfo m!"FEIT_WHOLE_EXPECTED_TYPE_PASS universes={actual.levelParams}; complete TYPE and all constructed contexts/results"

end Feit.Resume69OddDOriginalY0SameChiRegularFactorsOwnR69

run_cmd do
  let declaration := `Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected canonical-beta value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
      !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
      !info.type.hasFVar && !value.hasFVar do
    throwError "Selected serialized expression contains a placeholder or free variable"

feit_assert_module_axioms Feit.OddDOriginalY0SameChiRegularFactorsR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization
feit_report_type Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization
#print Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY0SameChiRegularFactorsR69.original_y0_same_selected_character_regular_factorization
    let info ← getConstInfo declaration
    unless ← isProp info.type do
      throwError "Expected proposition-valued original theorem"
    let required : Array Name := #[`G, `Classes, `D, `A, `N, `chi, `z0, `omega, `hz02, `hz0ne, `F, `sDual, `pDual, `hLang, `k, `reflection, `cParam, `hk2, `hs4, `hs2, `p, `rankS, `KCharge, `fCharge, `zetaCharge, `hPrimitiveCharge, `hOddCharge, `ACharge, `HCharge, `cliffCharge, `hFaithfulCharge, `zDualCharge, `hzDualCharge, `hScalarCharge, `bCharge, `uPlusCharge, `uZeroCharge, `hLiftCharge, `hPlusSquareCharge, `hZeroSquareCharge, `hPlusZeroCharge, `scalarFCharge, `PhiCharge, `hIntertwineCharge, `hCoefficientsCharge, `hFPlusCharge, `hFZeroCharge, `TCharge, `tailCharge, `hLiteralTCharge, `hPlusTailCharge, `hZeroTailCharge, `hFTailCharge, `ECharge, `JCharge, `planeFactorsCharge, `hLiteralFactorsCharge, `hPlusECharge, `hZeroECharge, `hPlusJCharge, `hZeroJCharge, `hFECharge, `hFJCharge, `xCharge, `piSCCharge, `hPiScalarCharge, `FqBarCharge, `hCoverSquareCharge, `hActualFCharge, `MCharge, `firstCharge, `hZeroMCharge, `hMWordCharge, `hMSquareCharge, `hESquareCharge, `hJSquareCharge, `hMMCharge, `hEECharge, `hJJCharge, `hEJCharge, `hMECharge, `hMJCharge, `hPlusMCharge, `bPrimeCharge, `hPrimeCharge, `hReflectionCharge, `pairCharge, `hDualityCharge, `Dtilde, `Ftilde, `q, `hfixedLift, `hkernelCentral, `sTilde, `hqs, `hFsTilde, `R, `hR, `hcommon, `T, `hsT, `hkernelT, `isMaxSplit, `hT, `hTtransport, `hGM, `LabelO, `LabelJ, `HO, `HJ, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `graph, `graphGroup, `hGraph, `dual, `hDual, `cusp, `staircase, `hCuspGraph, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO, `hCoefficientJ, `hCoefficientTuple, `transport, `hTransport, `lineEquiv, `character, `hG, `hN, `hcomplex, `hSV, `hConjugation, `hCentral, `rho, `hrho, `rClass, `hr, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `factorsG, `factorsH, `c1, `c2, `num, `den, `hookA, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `hUN, `hchi, `Fq, `psi, `hpsi, `dim, `pi, `X, `hTrace, `VDual, `VPrimal, `QDual, `QPrimal, `BDual, `BPrimal, `SODual, `SOPrimal, `dualCover, `toOriginalDual, `hNaturalDualSquare, `HPrimal, `APrimal, `cliffPrimal, `hCliffPrimal, `primalCover, `iN, `hInjectiveN, `FPrimal, `hFixedPointsN, `iNZ, `hCentreInclusion, `hPrimalScalar, `EPrimal, `hPrimalUnit, `hPrimalOrthogonal, `volumeCoeff, `hPrimalVolume, `scalarInclusion, `BTrace, `hNaturalTrace, `FZCharge, `hCentralFrobenius, `rootFDual, `rootFPrimal, `hRootFDual, `hRootFPrimal, `hRootFAdjoint, `finitePair, `hPairDescent, `hCanonicalPairing, `hScalarAlgebra, `JChain, `lengths, `coeff, `hcoeff, `hodd, `hchainDim, `hchainMult, `C, `indexChart, `Pbar, `Ubar, `piK, `hNaturalChain, `hChainGram, `rootCount, `xRoot, `yRoot, `rootScale, `hroot, `hRadical, `hShift, `hcentre, `hpPrimal, `hfPrimal, `hCardPrimal, `TReg, `HStandard, `sigmaPrime, `hSigmaPrime, `phiPinned, `graphPinned, `hPinnedCommute, `hPinnedGraphTwo, `primalTwist, `piStandard, `ePin, `Cpin, `Qpin, `Bstandard, `hPrimeNatural, `hGraphNatural, `hPinnedCover, `hPinnedGram, `hStandardPrime, `hGraphGram, `hGraphDet, `hGraphSquare, `hGraphPrime, `hPinnedBasis, `jReg, `FTReg, `FZPrimal, `hFZPrimal, `hjFReg, `hPinnedF, `modelReg, `hNmodel, `hjReg, `hModelInclusion, `hNaturalKernel, `hGeometricOnto, `hLangTReg, `hStandardGLS, `I, `hI, `BNat, `hNatSquare, `hNatAnti, `reflectionNat, `hReflectionNat, `hEvenWordNat, `hMNat, `hENat, `hJNat, `tNat, `hNatPlus, `hNatMinus, `hNatE, `hNatJ, `hNatParameter]
    let requiredContexts : Array Name := #[`hClass, `chosen, `U0, `theta0, `eN, `chart, `piF, `BChain]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n)
        | throwError "Missing SAME-object input {n}"
      return pair.2
    let has (e : Expr) (n : Name) : Bool :=
      (Expr.find? (fun t => t.isConstOf n) e).isSome
    let mentions (e x : Expr) : Bool := (Expr.find? (fun t => t == x) e).isSome
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) :
        MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Stored original/chart telescope exceeded its 512-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if requiredContexts.contains n ||
              #[`beta, `gPair, `hpositive, `hline, `hformula, `hdegree, `hfield,
                `hThetaField, `hproper, `hNoncentral, `hSurjective, `hRadicalEquiv,
                `hDimOne, `hirr, `hchiField, `hbetaField, `hmatched, `hActor,
                `hCentreWords, `hProjectionCharge, `hseparate, `hcoords, `hCanonicalBeta, `hfactor, `hproduct, `hcover, `hGeneration, `hPhiN, `hGammaN, `hAP, `hAG, `hBP, `hBG, `hThetaP, `hThetaG, `hKappaSurj].contains n then
            throwError "Unexpected supplied selection/projector/field/properness outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_Y0_BINDER {n}: {t}"
            if required.contains n then
              logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
            let found ← visit fuel (body.instantiate1 x) (xs.push (n,x))
            return (found.1, found.2 + 1)
        | .letE n t value body nondep =>
          unless requiredContexts.contains n do
            throwError "Unexpected outer context {n}"
          if n == `hClass then
            unless value.getAppFn.isConstOf
                ``Feit.OddDOriginalY0CommonClassR66.original_y0_common_supported_class do
              throwError "Common class is not produced by the exact original Taylor theorem"
          if n == `chosen then
            unless value.getAppFn.isConstOf ``Classical.choose && mentions value (← get xs `hClass) do
              throwError "Selected class is not the SAME proof-backed common class"
          if n == `U0 then
            unless has value ``Subgroup.subgroupOf && mentions value (← get xs `chosen) do
              throwError "U0 is not the literal selected subgroupOf"
          if n == `theta0 then
            unless value.getAppFn.isConstOf ``Feit.OddDOriginalSubgroupProjectorTransportR65.thetaInSubgroup &&
                mentions value (← get xs `chosen) do
              throwError "theta0 is not the actual selected pullback"
          if n == `piF then
            unless mentions value (← get xs `chart) && mentions value (← get xs `pi) &&
                mentions value (← get xs `eN) do
              throwError "Rational cover is not constructed from SAME chart/pi/fixed equivalence"
          logInfo m!"FEIT_STORED_Y0_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let found ← visit fuel (body.instantiate1 x) (xs.push (n,x))
            return (found.1.push n,found.2)
        | .mdata _ body => visit fuel body xs
        | _ =>
          logInfo m!"FEIT_STORED_Y0_CONCLUSION {e}"
          for n in required do
            unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
              throwError "Expected exactly one original/chart domain {n}"
          let actualChi ← get xs `chi
          let actualP ← get xs `p
          let expectedCentre ← mkAppM
            ``Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput
            #[actualP, ← get xs `FPrimal]
          unless ← isDefEq (← inferType (← get xs `hcentre)) expectedCentre do
            throwError "Finite-centre domain is not the SAME universe-general original provider"
          logInfo m!"FEIT_Y0_FINITE_CENTRE_PROVIDER {expectedCentre}"
          let actualG ← get xs `G
          let actualN ← get xs `N
          let actualRho ← get xs `rho
          unless ← isDefEq (← inferType (← get xs `HPrimal)) (mkSort (.succ .zero)) do
            throwError "New concrete original HPrimal presentation is not Type0"
          let phiPinned ← get xs `phiPinned
          let graphPinned ← get xs `graphPinned
          let rankSquare ← mkAppM ``HPow.hPow #[← get xs `rankS,mkNatLit 2]
          let twiceRankSquare ← mkAppM ``HMul.hMul #[mkNatLit 2,rankSquare]
          let actualRank ← mkAppM ``HAdd.hAdd #[twiceRankSquare,← get xs `cParam]
          let standardInput := `Feit.OddDOriginalRegularPairFactorizationR69.StandardAdjointAutomorphismInput
          let expectedStandard ← mkAppM standardInput
            #[actualRank,actualP,phiPinned,graphPinned,← get xs `hPinnedCommute]
          unless ← isDefEq (← inferType (← get xs `hStandardGLS)) expectedStandard do
            throwError "GLS input is not the exact uniform fixed-standard-model law"
          for (law,objects) in #[( `hModelInclusion, #[`modelReg,`N,`jReg,`iN]),
              (`hPinnedCover, #[`piK,`piStandard,`ePin,`Cpin]),
              (`hPinnedF, #[`ePin,`FPrimal,`phiPinned,`graphPinned,`fCharge,`primalTwist]),
              (`hPinnedBasis, #[`Cpin,`Qpin,`primalTwist]),
              (`hNmodel, #[`N,`modelReg,`jReg,`FPrimal,`FTReg]),
              (`hNaturalKernel, #[`piStandard,`HStandard]),
              (`hGeometricOnto, #[`piStandard,`Bstandard]),
              (`hLangTReg, #[`FTReg,`TReg])] do
            let lawType ← inferType (← get xs law)
            for object in objects do
              unless mentions lawType (← get xs object) do
                throwError "Original model law {law} omits SAME {object}"
          logInfo m!"FEIT_Y0_STANDARD_MODEL_INPUT {expectedStandard}"
          let actualI ← get xs `I
          let chiStabilizer ← mkAppM ``Feit.SelectorStabilizerGeometryR2.automorphisms #[actualChi]
          let expectedHI ← mkAppM ``LE.le #[actualI,chiStabilizer]
          unless ← isDefEq (← inferType (← get xs `hI)) expectedHI do
            throwError "Actor domain is not actual I<=automorphisms SAME chi"
          let inclusion ← mkAppM ``Subgroup.subtype #[actualN]
          let expectedAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion,actualChi,actualRho]
          unless ← isDefEq (← inferType (← get xs `hchi)) expectedAbove do
            throwError "Occurrence is not SAME GIVEN chi under rho"
          let mut result := e
          for index in [:2] do
            unless result.getAppFn.isConstOf ``And && result.getAppArgs.size == 2 do
              throwError "Expected original rho line and unique support before g"
            let clause := result.getAppArgs[0]!
            if index == 0 then
              unless clause.getAppFn.isConstOf ``Eq && has clause ``Module.finrank &&
                  mentions clause actualRho && mentions clause (← get xs `chosen) do
                throwError "Rho line is not at SAME selected class"
            if index == 1 then
              unless clause.isForall && mentions clause (← get xs `chosen) do
                throwError "Expected unique positive Taylor support at chosen"
            logInfo m!"FEIT_Y0_COMMON_CLAUSE {index}: {clause}"
            result := result.getAppArgs[1]!
          unless result.getAppFn.isConstOf ``Exists && result.getAppArgs.size == 2 do
            throwError "Expected actual prescribed-chi conjugation g as output"
          match result.getAppArgs[1]! with
          | .lam gn gt gb gbi =>
            unless ← isDefEq gt actualG do
              throwError "Conjugating output is not in SAME ambient G"
            withLocalDecl gn gbi gt fun g => do
              logInfo m!"FEIT_Y0_GIVEN_CONJUGATOR {gn}: {gt}"
              let rec resultContexts (left : Nat) (r : Expr) (ys : Array (Name × Expr)) : MetaM Unit := do
                match left with
                | k + 1 =>
                  match r with
                  | .letE n t value body nondep =>
                    unless (k == 1 && n == `Ug) || (k == 0 && n == `thetag) do
                      throwError "Expected exactly Ug and thetag result lets"
                    unless mentions value g do
                      throwError "Result pair does not use SAME output g"
                    if n == `Ug then
                      unless has value ``Subgroup.map && mentions value (← get xs `U0) do
                        throwError "Ug is not the SAME selected subgroup conjugate"
                    if n == `thetag then
                      unless value.getAppFn.isConstOf ``Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta &&
                          mentions value (← get xs `theta0) do
                        throwError "thetag is not the SAME selected theta conjugate"
                    logInfo m!"FEIT_Y0_RESULT_CONTEXT {n}: {t} := {value}"
                    withLetDecl n t value (nondep := nondep) fun x =>
                      resultContexts k (body.instantiate1 x) (ys.push (n,x))
                  | _ => throwError "Missing literal output pair context"
                | 0 =>
                  let Ug ← get ys `Ug
                  let thetag ← get ys `thetag
                  let mut tail := r
                  for index in [:2] do
                    unless tail.getAppFn.isConstOf ``And && tail.getAppArgs.size == 2 do
                      throwError "Expected SAME projector line and derived irreducibility"
                    let clause := tail.getAppArgs[0]!
                    unless mentions clause actualChi && mentions clause Ug && mentions clause thetag do
                      throwError "Projector conclusion changes chi/Ug/thetag"
                    if index == 0 then
                      unless clause.getAppFn.isConstOf ``Eq && has clause ``Module.finrank do
                        throwError "Expected dimension-one projector equality"
                    if index == 1 then
                      unless clause.getAppFn.isConstOf ``Representation.IsIrreducible do
                        throwError "Expected derived canonical projector irreducibility"
                    logInfo m!"FEIT_Y0_PROJECTOR_CLAUSE {index}: {clause}"
                    tail := tail.getAppArgs[1]!
                  unless tail.getAppFn.isConstOf ``Exists && tail.getAppArgs.size == 2 do
                    throwError "Expected canonical beta as existential output"
                  match tail.getAppArgs[1]! with
                  | .lam bn bt bb bbi =>
                    unless bt.getAppFn.isConstOf ``Feit.Irr &&
                        has bt ``Feit.SelectorStabilizerGeometryR2.originalLower &&
                        mentions bt Ug && mentions bt thetag do
                      throwError "Beta is not a character of SAME literal pair stabilizer"
                    withLocalDecl bn bbi bt fun beta => do
                      logInfo m!"FEIT_Y0_CANONICAL_BETA {bn}: {bt}"
                      let mut clauses := bb.instantiate1 beta
                      let thetaDegree ← mkAppM ``Feit.Irr.degree #[thetag]
                      let thetaField ← mkAppM ``Feit.Irr.field #[thetag]
                      let betaDegree ← mkAppM ``Feit.Irr.degree #[beta]
                      let chiField ← mkAppM ``Feit.Irr.field #[actualChi]
                      let betaField ← mkAppM ``Feit.Irr.field #[beta]
                      let primeField ← mkAppM ``Feit.cyclotomicField #[actualP]
                      let compositum ← mkAppM ``Max.max #[chiField,primeField]
                      for index in [:8] do
                        unless clauses.getAppFn.isConstOf ``And && clauses.getAppArgs.size == 2 do
                          throwError "Expected all eight leading canonical-beta facts"
                        let clause := clauses.getAppArgs[0]!
                        if index == 0 then
                          unless clause.getAppFn.isConstOf ``LT.lt &&
                              has clause ``Feit.SelectorStabilizerGeometryR2.originalLower &&
                              mentions clause Ug && mentions clause thetag do
                            throwError "Expected SAME literal lower properness"
                        if index == 1 then
                          unless ← isDefEq clause (← mkEq thetaDegree (mkNatLit 1)) do
                            throwError "Expected actual thetag degree one"
                        if index == 2 then
                          unless ← isDefEq clause (← mkEq thetaField primeField) do
                            throwError "Expected SAME thetag field CFp"
                        if index == 3 then
                          unless clause.isForall && mentions clause beta && mentions clause actualChi &&
                              has clause ``Feit.SourceSelectorCoverR2.betaRepresentation do
                            throwError "Expected canonical whole projector trace"
                        if index == 4 then
                          unless ← isDefEq clause (← mkEq betaDegree (mkNatLit 1)) do
                            throwError "Expected SAME beta degree one"
                        if index == 5 then
                          unless clause.getAppFn.isConstOf ``Eq &&
                              has clause ``Feit.characterInnerProduct && mentions clause beta &&
                              mentions clause actualChi do
                            throwError "Expected actual beta/chi restriction multiplicity one"
                        if index == 6 then
                          unless ← isDefEq clause (← mkAppM ``LE.le #[chiField,primeField]) do
                            throwError "Expected GIVEN chi field upper bound at SAME p"
                        if index == 7 then
                          unless ← isDefEq clause (← mkEq betaField compositum) do
                            throwError "Expected SAME beta.field = GIVEN chi.field join CFp"
                        logInfo m!"FEIT_Y0_CANONICAL_BETA_CLAUSE {index}: {clause}"
                        clauses := clauses.getAppArgs[1]!
                      unless clauses.getAppFn.isConstOf ``And && clauses.getAppArgs.size == 2 do
                        throwError "Expected exact beta field followed by actual regular/pair factorization"
                      unless ← isDefEq clauses.getAppArgs[0]! (← mkEq betaField primeField) do
                        throwError "Expected final SAME beta.field=CFp"
                      logInfo m!"FEIT_Y0_EXACT_PRIME_FIELD {clauses.getAppArgs[0]!}"
                      let actor := clauses.getAppArgs[1]!
                      match actor with
                      | .forallE an actorType ab abi =>
                        let actualIType ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[actualI]]
                        unless ← isDefEq actorType actualIType do
                          throwError "Actor is not the SAME specified subgroup I"
                        withLocalDecl an abi actorType fun alpha => do
                          let firstExists := ab.instantiate1 alpha
                          unless firstExists.getAppFn.isConstOf ``Exists && firstExists.getAppArgs.size == 2 do
                            throwError "Missing actual regular-G representative"
                          match firstExists.getAppArgs[1]! with
                          | .lam rn rt rb rbi =>
                            unless ← isDefEq rt actualG do
                              throwError "Regular representative changed G or silently substituted N"
                            withLocalDecl rn rbi rt fun aReg => do
                              let secondExists := rb.instantiate1 aReg
                              unless secondExists.getAppFn.isConstOf ``Exists && secondExists.getAppArgs.size == 2 do
                                throwError "Missing SAME pair stabilizer representative"
                              match secondExists.getAppArgs[1]! with
                              | .lam pn pt pb pbi =>
                                let actualPair ← mkAppM ``Feit.EmbeddedPairAutomorphismsR3.pairStabilizer #[Ug,thetag]
                                let actualPairType ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[actualPair]]
                                unless ← isDefEq pt actualPairType do
                                  throwError "Pair factor is not the SAME Ug/thetag stabilizer"
                                withLocalDecl pn pbi pt fun bPair => do
                                  let normalConj ← mkAppOptM ``MulAut.conjNormal
                                    #[some actualG,none,some actualN,none]
                                  let regularAction ← mkAppM ``DFunLike.coe #[normalConj,aReg]
                                  let pairAction ← mkAppM ``Subtype.val #[bPair]
                                  let product ← mkAppM ``HMul.hMul #[regularAction,pairAction]
                                  let alphaValue ← mkAppM ``Subtype.val #[alpha]
                                  let equation ← mkEq alphaValue product
                                  let regularFixed ← mkEq (← mkAppM ``Feit.Irr.automorphism
                                    #[regularAction,actualChi]) actualChi
                                  let pairFixed ← mkEq (← mkAppM ``Feit.Irr.automorphism
                                    #[pairAction,actualChi]) actualChi
                                  let bothFixed ← mkAppM ``And #[regularFixed,pairFixed]
                                  let expectedResult ← mkAppM ``And #[equation,bothFixed]
                                  unless ← isDefEq (pb.instantiate1 bPair) expectedResult do
                                    throwError "Final SAME I/g/beta factorization and both chi-fixations differ"
                                  logInfo m!"FEIT_Y0_EXACT_CHARACTER_FIXED_FACTORS {expectedResult}"
                              | _ => throwError "Malformed pair-factor existential"
                          | _ => throwError "Malformed regular-factor existential"
                      | _ => throwError "Missing factorization for the specified actor subgroup I"
                  | _ => throwError "Malformed beta predicate"
              resultContexts 2 (gb.instantiate1 g) #[]
          | _ => throwError "Malformed conjugator predicate"
          return (#[],0)
    -- Expose exactly the owned stored proposition at its saturated target head.
    -- Beta application preserves its original result lets (no zeta reduction).
    let statementName := Lean.mkPrivateNameCore
      `Feit.OddDOriginalY0SameChiRegularFactorsR69
      `Feit.OddDOriginalY0SameChiRegularFactorsR69.original_same_chi_statement_closed
    let statementInfo ← getConstInfo statementName
    let .defnInfo statementDefinition ← pure statementInfo
      | throwError "Stored original statement is not the exact owned definition"
    if statementInfo.isUnsafe || statementInfo.isPartial then
      throwError "Stored original statement is unsafe or partial"
    for expression in #[statementInfo.type, statementDefinition.value] do
      if expression.hasSorry || expression.hasSyntheticSorry || expression.hasMVar ||
          expression.hasFVar || expression.hasLooseBVars then
        throwError "Stored original statement is not closed and clean"
      Meta.check expression
    unless statementInfo.levelParams.length == info.levelParams.length do
      throwError "Owned statement and original theorem universe counts differ"
    let theoremLevels := info.levelParams.map Level.param
    let rec exposeTarget (fuel : Nat) (expression : Expr) (parameters : Array Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Owned statement prefix exceeded512"
      | fuel+1 =>
        match expression with
        | .forallE n ty body bi =>
          withLocalDecl n bi ty fun parameter => do
            let expanded ← exposeTarget fuel (body.instantiate1 parameter) (parameters.push parameter)
            return .forallE n ty (expanded.abstract #[parameter]) bi
        | .mdata data body => return .mdata data (← exposeTarget fuel body parameters)
        | _ =>
          let .const head levels := expression.getAppFn
            | throwError "Original result is not the single owned statement application"
          unless head == statementName && levels == theoremLevels do
            throwError "Wrong owned statement head or rigid positional universes"
          let arguments := expression.getAppArgs
          unless parameters.size == 279 && arguments.size == parameters.size &&
              statementDefinition.value.getNumHeadLambdas == parameters.size do
            throwError "Owned statement is not exactly saturated at all279 initial slots"
          for i in [:arguments.size] do
            unless arguments[i]! == parameters[i]! do
              throwError "Owned statement argument differs at slot{i}"
          let expanded :=
            (statementDefinition.value.instantiateLevelParams statementInfo.levelParams levels).beta arguments
          if expanded.hasSorry || expanded.hasSyntheticSorry || expanded.hasMVar ||
              expanded.hasLooseBVars || (expanded.abstract parameters).hasFVar then
            throwError "Expanded owned result has a placeholder or foreign local variable"
          match expanded with
          | .letE n _ _ _ _ =>
            unless n == `hClass do throwError "Owned result lost its original first constructed let"
          | _ => throwError "Owned result did not preserve the original let structure"
          Meta.check expanded
          unless ← isProp expanded do throwError "Expanded owned result is not a proposition"
          unless ← isDefEq expression expanded do
            throwError "Owned result exposure changed the actual target"
          logInfo m!"FEIT_OWNED_STATEMENT_EXPOSURE {statementName}: arguments={arguments.size}; levels={levels}; exactIdentity=true; betaOnly=true; exposures=1"
          return expanded
    let expandedType ← exposeTarget 512 info.type #[]
    if expandedType.hasSorry || expandedType.hasSyntheticSorry || expandedType.hasMVar ||
        expandedType.hasFVar || expandedType.hasLooseBVars then
      throwError "Rebuilt original TYPE is not closed and clean"
    Meta.check expandedType
    unless ← isDefEq info.type expandedType do
      throwError "Rebuilt original TYPE differs from stored actual TYPE"
    for shortName in #[`fixedEquiv, `rationalChart] do
      let provider := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
        (`Feit.OddDOriginalY0CanonicalBetaFieldR67 ++ shortName)
      unless (Expr.find? (fun t => t.isConstOf provider) expandedType).isSome do
        throwError "Missing exact cached provider {provider}"
      logInfo m!"FEIT_CACHED_PROVIDER_USE {provider}"
    let (contexts, count) ← visit 512 expandedType #[]
    for n in requiredContexts do
      unless (contexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one original constructed context {n}"
    unless count == 354 && contexts.size == 8 do
      throwError "Expected354 original/chart/pinned-model domains and8 outer constructed lets"
    logInfo m!"FEIT_STORED_Y0_CONTEXT_PASS {count} domains; {required.size} names; {contexts.size} outer lets; SAME g and beta checked"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0SameChiRegularFactorsR69
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing original canonical-beta module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing complete module inventory"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Inventory type contains a placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Unexpected valueless declaration in this theorem/definition-only module: {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Inventory value contains a placeholder/free variable: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"


run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0SameChiRegularFactorsR69
    let privateName (n : Name) := Lean.mkPrivateNameCore ns (ns ++ n)
    let main := ns ++ `original_y0_same_selected_character_regular_factorization
    let pairs := #[(main,
      #[`Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field,
        `Feit.OddDOriginalY0OrderedSpinProjectionR69.original_finite_centre_words,
        `Feit.OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection,
        `Feit.OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization,
        `Feit.OddDOriginalSubgroupProjectorTransportR65.finrank_space_eq,
        privateName `extend_same_selected_regular_factors]),
      (privateName `extend_same_selected_regular_factors,
        #[`Feit.OddDOriginalY0CharacterFixedFactorsR69.character_fixed_factors,
          `Feit.OddDOriginalY0CommonClassR66.rho_projector_conjugate_finrank,
          privateName `regular_pair_factorization_after_conjugation]),
      (privateName `regular_pair_factorization_after_conjugation,
        #[privateName `pair_member_after_conjugation]),
      (privateName `pair_member_after_conjugation,
        #[`Feit.EmbeddedPairAutomorphismsR3.mem_of_equiv])]
    for (target,required) in pairs do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing provider root"
      let mut pending := #[value]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut popped : Nat := 0
      while !pending.isEmpty && found.size < required.size && popped < 65536 do
        let e := pending.back!
        pending := pending.pop
        popped := popped+1
        let key : ExprStructEq := ⟨e⟩
        if seen.contains key then continue
        seen := seen.insert key
        match e with
        | .const n _ => if required.contains n && !found.contains n then found := found.push n
        | .app f a => pending := pending.push a |>.push f
        | .lam _ t b _ | .forallE _ t b _ => pending := pending.push t |>.push b
        | .letE _ t v b _ => pending := pending.push t |>.push v |>.push b
        | .mdata _ b | .proj _ _ b => pending := pending.push b
        | _ => pure ()
      for n in required do
        unless found.contains n do
          throwError "Required direct edge absent-or-cut {target}->{n}; popped={popped}; pending={pending.size}"
      logInfo m!"FEIT_PROVIDER_EDGES {target}: {found}; popped={popped}"

    let mainInfo ← getConstInfo main
    let some mainValue := mainInfo.value? (allowOpaque := true) | throwError "Missing main value"
    for (shortName,e) in #[(`two_ne_zero_of_primitive_eight,mainValue)] do
      let provider := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
        (`Feit.OddDOriginalY0CanonicalBetaFieldR67 ++ shortName)
      unless (Expr.find? (fun t => t.isConstOf provider) e).isSome do
        throwError "Missing exact cached provider {provider}"
      logInfo m!"FEIT_CACHED_PROVIDER_USE {provider}"
    for shortName in #[`pair_member_after_conjugation,`regular_pair_factorization_after_conjugation,
        `extend_same_selected_regular_factors] do
      let declaration := privateName shortName
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true) | throwError "Missing new transport value"
      logInfo m!"FEIT_NEW_HELPER_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_NEW_HELPER_BODY {declaration}: {value}"
      forallTelescope info.type fun hypotheses conclusion => do
        for hypothesis in hypotheses do
          let hypothesisType ← inferType hypothesis
          logInfo m!"FEIT_NEW_HELPER_DOMAIN {declaration} {hypothesis}: {hypothesisType}"
          if ← isDefEq hypothesisType conclusion then
            throwError "New transport has direct conclusion hypothesis: {declaration}"
        logInfo m!"FEIT_NEW_HELPER_RESULT {declaration}: {conclusion}"
      logInfo m!"FEIT_NEW_HELPER_NO_DIRECT_PASS {declaration}"

-- Closed exact provider quotations use independent rigid levels. Only this
-- command disables quotation hygiene, following the accepted R67 audit.
open Feit
open Feit.OddDOriginalSpinRadicalThetaR58
universe uActorN uActorH uActorF uActorI uActorJ uActorK
set_option hygiene false in
run_cmd do
  liftTermElabM do
    let fixedType ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {N : Type uActorN} {H : Type uActorH} [Group N] [Group H]
        (i : N →* H) (hi : Function.Injective i) (F : H →* H)
        (hF : ∀ h, F h = h ↔ ∃ n, i n = h), N ≃* fixedSpin F)) none
    let chartType ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {F : Type uActorF} [Field F]
        {I : Type uActorI} {J : Type uActorJ}
        [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (C : (Matrix I I F)ˣ) (e : I ≃ J), Matrix I I F ≃ₐ[F] Matrix J J F)) none
    let twoType ← Lean.Elab.Term.elabTerm (← `(term|
      ∀ {F : Type uActorF} {K : Type uActorK} [Field F] [Field K]
        (i : F →+* K) (zeta : K) (hzeta : IsPrimitiveRoot zeta 8), (2 : F) ≠ 0)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let fixedType ← instantiateMVars fixedType
    let chartType ← instantiateMVars chartType
    let twoType ← instantiateMVars twoType
    let levelAtInput (type : Expr) (wanted : Name) : MetaM Name := do
      let rec seek (fuel : Nat) (e : Expr) : MetaM Name := do
        match fuel with
        | 0 => throwError "Bounded cached-type input search exhausted"
        | fuel + 1 =>
          match e with
          | .forallE n t body _ =>
            if n == wanted then
              match t with
              | .sort (.succ (.param u)) => return u
              | _ => throwError "Expected an independent Type universe at {wanted}: {t}"
            else seek fuel body
          | .mdata _ body => seek fuel body
          | _ => throwError "Missing cached-type carrier {wanted}"
      seek 64 type
    let entries : Array (Name × Expr × Array (Name × Name)) := #[
      (`fixedEquiv,fixedType,#[(`N,`uActorN),(`H,`uActorH)]),
      (`rationalChart,chartType,#[(`F,`uActorF),(`I,`uActorI),(`J,`uActorJ)]),
      (`two_ne_zero_of_primitive_eight,twoType,#[(`F,`uActorF),(`K,`uActorK)])]
    for (shortName,expected,carriers) in entries do
      let declaration := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
        (`Feit.OddDOriginalY0CanonicalBetaFieldR67 ++ shortName)
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing exact cached provider value {declaration}"
      unless !expected.hasMVar && !expected.hasFVar && !expected.hasSorry &&
          !expected.hasSyntheticSorry do
        throwError "Expected provider TYPE contains a placeholder or free variable: {declaration}"
      let mut actualLevels : Array Name := #[]
      let mut expectedLevels : List Level := []
      for (carrier,rigid) in carriers do
        let actual ← levelAtInput info.type carrier
        if actualLevels.contains actual then
          throwError "Cached provider identifies distinct carrier universes {declaration}"
        actualLevels := actualLevels.push actual
        expectedLevels := expectedLevels ++ [Level.param rigid]
      unless info.levelParams.length == actualLevels.size &&
          info.levelParams.all actualLevels.contains do
        throwError "Unexpected cached provider universe parameters {declaration}"
      let actualType := info.type.instantiateLevelParams actualLevels.toList expectedLevels
      unless ← isDefEq actualType expected do
        throwError "Cached provider differs from complete expected TYPE {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
          !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do
        throwError "Cached provider contains placeholder/free variable {declaration}"
      logInfo m!"FEIT_PROVIDER_CHECKED {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_PROVIDER_COMPLETE_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_PROVIDER_EXPECTED_TYPE {declaration}: {expected}"
      logInfo m!"FEIT_PROVIDER_EXACT_TYPE_PASS {declaration}: independent carrier universes={actualLevels}"
