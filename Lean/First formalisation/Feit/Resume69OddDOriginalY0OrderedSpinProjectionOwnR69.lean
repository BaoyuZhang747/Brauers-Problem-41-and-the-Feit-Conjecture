import Feit.AxiomGate
import Feit.OddDOriginalY0OrderedSpinProjectionR69

/-! Fresh exact audit. Expected propositions below are data used for stored-TYPE
comparison; they prove no mathematical assertion and are never public premises.
The field telescope is also compared independently with the accepted A5 TYPE on
its SAME objects, omitting only the two locally derived proof arguments. -/
open Lean Meta Elab Command
open scoped Classical BigOperators Matrix
open Module Polynomial Feit
open Feit.OddDOriginalY0NaturalCoverPairingR67
open Feit.OddDOriginalY0OrderedSpinProjectionR69
open Feit.IsotypicStabilizerTraceR2 Feit.OddDOriginalSubgroupProjectorTransportR65
open Feit.OddDOriginalY0GivenPairLineR66
open Feit.OddDOriginalDistinctComponentR59 Feit.OddDOriginalCuspDenominatorR59
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
noncomputable section
namespace Feit.Resume69OddDOriginalY0OrderedSpinProjectionOwnR69

private def expectedProjection
    {K V C H D : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring C] [Algebra K C] [Group H] [Group D]
    (s c : ℕ) (B : Basis (Index s c) K V)
    (iota : V →ₗ[K] C) (hiota : Function.Injective iota)
    (hSquare : ∀ i, iota (B i) * iota (B i) = 1)
    (hAnti : ∀ i j, i ≠ j → iota (B i) * iota (B j) = -(iota (B j) * iota (B i)))
    (cliff : H →* C) (SO : Subgroup (V ≃ₗ[K] V)) (natural : H →* SO)
    (hNatural : ∀ h v, iota ((natural h).val v) = cliff h * iota v * cliff h⁻¹)
    (reflection : Index s c → V ≃ₗ[K] V)
    (hReflection : ∀ i j, reflection i (B j) =
      ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (hEvenWord : ∀ word : List (Index s c), ∀ h : H, Even word.length →
      cliff h = (word.map (fun i => iota (B i))).prod →
      (natural h).val = (word.map reflection).prod)
    (T : H) (R : Fin c → H) (zeta : K) (hZeta : IsPrimitiveRoot zeta 8)
    (hT : cliff T = (List.ofFn (fun i => iota (B (.inl (i, true))))).prod)
    (hR : ∀ j, cliff (R j) = algebraMap K C ((zeta + zeta⁻¹)⁻¹) *
      (1 + iota (B (.inr (j, false))) * iota (B (.inr (j, true)))))
    (tNat : SO)
    (hPlus : ∀ i, tNat.val (B (.inl (i, false))) = B (.inl (i, false)))
    (hMinus : ∀ i, tNat.val (B (.inl (i, true))) = -B (.inl (i, true)))
    (hE : ∀ j, tNat.val (B (.inr (j, false))) = -B (.inr (j, true)))
    (hJ : ∀ j, tNat.val (B (.inr (j, true))) = B (.inr (j, false)))
    (pi : SO →* D) (piSC : H →* D) (hSquarePi : pi.comp natural = piSC)
    (sDual : D) (hParameter : pi tNat = sDual) : Prop :=
    natural (T * (List.ofFn R).prod) = tNat ∧
    piSC (T * (List.ofFn R).prod) = sDual

section CentreContract
private def expectedCentreWords {K V C HPrimal N : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Ring C] [Algebra K C] [Group HPrimal] [Group N]
  {n : ℕ} (hn : 2 ≤ n) (Q : QuadraticForm K V)
  (B : Basis (Fin n ⊕ Fin n) K V) (SO : Subgroup (V ≃ₗ[K] V))
  (cliffPrimal : HPrimal →* C) (primalCover : NaturalCoverInput n Q B SO cliffPrimal)
  (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
  (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
  (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
  (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
  (hPrimalScalar : cliffPrimal (iN (z0 : N)) = -1)
  (EPrimal : Basis (Fin (2*n)) K V) (hPrimalUnit : ∀ i, Q (EPrimal i) = 1)
  (hPrimalOrthogonal : ∀ i j, i ≠ j → Q (EPrimal i + EPrimal j) = 2)
  (volumeCoeff : Kˣ) (hPrimalVolume : cliffPrimal (iN (omega : N)) =
    algebraMap K C (volumeCoeff : K) * (List.ofFn (fun i => primalCover.iota (EPrimal i))).prod)
  (zeta : K) (hZeta : IsPrimitiveRoot zeta 8) : Prop :=
    ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b
end CentreContract

section FieldContract
variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

private def expectedField
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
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
    {HPrimal APrimal : Type*} [Group HPrimal] [Ring APrimal] [Algebra KCharge APrimal]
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
    (BNat : Basis (Index rankS cParam) KCharge VDual)
    (hNatSquare : ∀ i, dualCover.iota (BNat i) * dualCover.iota (BNat i) = 1)
    (hNatAnti : ∀ i j, i ≠ j → dualCover.iota (BNat i) * dualCover.iota (BNat j) =
      -(dualCover.iota (BNat j) * dualCover.iota (BNat i)))
    (reflectionNat : Index rankS cParam → VDual ≃ₗ[KCharge] VDual)
    (hReflectionNat : ∀ i j, reflectionNat i (BNat j) =
      ((-1 : KCharge) ^ (if i = j then 1 else 0)) • BNat j)
    (hEvenWordNat : ∀ word : List (Index rankS cParam), ∀ h : HCharge,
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
    chi.field ≤ cyclotomicField p
end FieldContract

private def expectedReflectionWord
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I]
    (B : Module.Basis I K V) (r : I → (V ≃ₗ[K] V))
    (h : ∀ i j, r i (B j) = ((-1 : K) ^ (if i = j then 1 else 0)) • B j)
    (L : List I) (j : I) : Prop :=
    (L.map r).prod (B j) =
      ((-1 : K) ^ ((L.map (fun i => if i = j then 1 else 0)).sum)) • B j

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0OrderedSpinProjectionR69
    let env ← getEnv
    let some moduleIndex := env.getModuleIdx? ns | throwError "Missing exact new module"
    let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
    let selected := #[ns ++ `Index, ns ++ `original_ordered_spin_projection, ns ++ `original_finite_centre_words,
      ns ++ `original_y0_ordered_spin_given_field_le,
      Lean.mkPrivateNameCore ns (ns ++ `plane_left),
      Lean.mkPrivateNameCore ns (ns ++ `plane_right),
      Lean.mkPrivateNameCore ns (ns ++ `plane_other),
      Lean.mkPrivateNameCore ns (ns ++ `natural_of_intertwining),
      Lean.mkPrivateNameCore ns (ns ++ `ordered_planes_apply)]
    for declaration in selected do
      unless data.constNames.contains declaration do throwError "Selected name is outside actual module inventory"
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true) | throwError "Missing selected stored value"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
          !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do throwError "Selected stored placeholder/free variable"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
      forallTelescope info.type fun xs result => do
        for x in xs do logInfo m!"FEIT_DOMAIN {declaration}: {x}: {← inferType x}"
        logInfo m!"FEIT_RESULT {declaration}: {result}"

feit_assert_module_axioms Feit.OddDOriginalY0OrderedSpinProjectionR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0OrderedSpinProjectionR69.original_finite_centre_words
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0OrderedSpinProjectionR69.original_y0_ordered_spin_given_field_le

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0OrderedSpinProjectionR69
    let cachedNS := `Feit.OddDOriginalY1NaturalInverterR67
    let cached := Lean.mkPrivateNameCore cachedNS (cachedNS ++ `reflection_word_apply)
    let env ← getEnv
    let some cachedIndex := env.getModuleIdx? cachedNS | throwError "Missing cached helper module"
    let some cachedData := env.header.moduleData[cachedIndex.toNat]? | throwError "Missing cached helper inventory"
    unless cachedData.constNames.contains cached do throwError "Cached helper not in actual selected parent"
    -- The expected definitions contain lambda binders and a proposition body.
    -- Change only these outer lambdas to forall; do not unfold any proof.
    let rec propositionType (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Expected proposition telescope exceeded512"
      | fuel+1 =>
        match e with
        | .lam n ty b bi => return .forallE n ty (← propositionType fuel b) bi
        | .mdata _ b => propositionType fuel b
        | .letE .. => throwError "Unexpected expected-contract outer let"
        | _ => return e
    for (actualName, expectedName, expectedCount) in #[
        (ns ++ `original_ordered_spin_projection, ``expectedProjection, 42),
        (ns ++ `original_finite_centre_words, ``expectedCentreWords, 37),
        (ns ++ `original_y0_ordered_spin_given_field_le, ``expectedField, 277),
        (cached, ``expectedReflectionWord, 12)] do
      let actual ← getConstInfo actualName
      let expected ← getConstInfo expectedName
      let some expectedValue := expected.value? (allowOpaque := true) | throwError "Missing expected contract"
      unless actual.levelParams.length == expected.levelParams.length do
        throwError "Actual/expected independent universe counts differ {actualName}"
      if actualName == cached then
        unless actual.levelParams.length == 3 do throwError "Reflection helper requires three independent universes"
      let levels := (List.range actual.levelParams.length).map fun i => Level.param (`uAudit ++ Name.num .anonymous i)
      let actualType := actual.type.instantiateLevelParams actual.levelParams levels
      let expectedValue := expectedValue.instantiateLevelParams expected.levelParams levels
      let expectedType ← propositionType 512 expectedValue
      unless !expectedType.hasMVar && !expectedType.hasFVar do throwError "Unclosed expected TYPE"
      unless ← isDefEq actualType expectedType do throwError "Complete stored TYPE differs from exact expected contract {actualName}"
      forallTelescope actualType fun xs result => do
        unless xs.size == expectedCount do throwError "Unexpected stored binder count {actualName}: {xs.size}"
        logInfo m!"FEIT_COMPLETE_TYPE_PASS {actualName}: binders={xs.size}; levels={actual.levelParams}; result={result}"
      let some value := actual.value? (allowOpaque := true) | throwError "Missing actual stored value"
      unless !actual.type.hasSorry && !actual.type.hasSyntheticSorry && !actual.type.hasMVar &&
          !actual.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
          !value.hasMVar && !value.hasFVar do throwError "Actual provider contains placeholder/free variable"
      let axioms ← Lean.collectAxioms actualName
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do throwError "Unexpected provider axiom {a}"
      logInfo m!"FEIT_PROVIDER_TYPE {actualName}: {actual.type}"
      logInfo m!"FEIT_PROVIDER_AXIOMS {actualName}: {axioms}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY0OrderedSpinProjectionR69.original_y0_ordered_spin_given_field_le
    let parent := `Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le
    let added : Array Name := #[`BNat,`hNatSquare,`hNatAnti,`reflectionNat,`hReflectionNat,
      `hEvenWordNat,`hMNat,`hENat,`hJNat,`tNat,`hNatPlus,`hNatMinus,`hNatE,`hNatJ,`hNatParameter]
    let removed : Array Name := #[`hCentreWords,`hProjectionCharge]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n) | throwError "Missing SAME input {n}"
      return pair.2
    let app (f x : Expr) : MetaM Expr := mkAppM ``DFunLike.coe #[f,x]
    let removedType (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      if n == `hProjectionCharge then
        let factors ← mkAppM ``List.ofFn #[(← get xs `planeFactorsCharge)]
        let product ← mkAppM ``List.prod #[factors]
        let word ← mkAppM ``HMul.hMul #[(← get xs `TCharge),product]
        return ← mkEq (← app (← get xs `piSCCharge) word) (← get xs `sDual)
      else
        let z0 ← get xs `z0
        let omega ← get xs `omega
        withLocalDeclD `z (← inferType z0) fun z => do
          withLocalDeclD `a (mkConst ``Nat) fun a => do
            withLocalDeclD `b (mkConst ``Nat) fun b => do
              let za ← mkAppM ``HPow.hPow #[z0,a]
              let wb ← mkAppM ``HPow.hPow #[omega,b]
              let equation ← mkEq z (← mkAppM ``HMul.hMul #[za,wb])
              let eb ← mkAppM ``Exists #[(← mkLambdaFVars #[b] equation)]
              let ea ← mkAppM ``Exists #[(← mkLambdaFVars #[a] eb)]
              mkForallFVars #[z] ea
    let rec parentInputs (fuel : Nat) (e result : Expr) (xs : Array (Name × Expr))
        (used : Array Name) (count removedCount : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Parent telescope exceeded512"
      | fuel+1 =>
        match e with
        | .forallE n ty b bi =>
          if removed.contains n then
            unless ← isDefEq ty (← removedType xs n) do throwError "Deleted parent premise has unexpected actual-object formula {n}"
            logInfo m!"FEIT_DELETED_DERIVED_DOMAIN {n}: {ty}"
            -- Audit-only local proof for comparing later parent domains. It is
            -- not added to the mathematical theorem or used as its proof.
            withLocalDecl n bi ty fun omitted =>
              parentInputs fuel (b.instantiate1 omitted) result xs used (count+1) (removedCount+1)
          else
            let arg ← if bi == .instImplicit then synthInstance ty else get xs n
            unless ← isDefEq (← inferType arg) ty do throwError "Inherited A5 input has changed SAME-object type {n}"
            logInfo m!"FEIT_PARENT_INPUT {n}: {ty} := {arg}"
            parentInputs fuel (b.instantiate1 arg) result xs
              (if bi == .instImplicit then used else used.push n) (count+1) removedCount
        | .mdata _ b => parentInputs fuel b result xs used count removedCount
        | .letE .. => throwError "Unexpected inherited A5 outer let"
        | _ =>
          unless count == 264 && removedCount == 2 && used.size == 233 do
            throwError "Unexpected original A5 context/count"
          unless ← isDefEq e result do throwError "Field conclusion differs from actual A5 SAME chi/p result"
          for (n,_) in xs do
            unless used.contains n || added.contains n do
              throwError "Unexpected ordinary input {n}"
          logInfo m!"FEIT_A5_CONTEXT_PASS inherited={count}; deleted={removedCount}; identityNames={used.size}; added={added.size}; RESULT={result}"
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) (count ordinary : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "New field telescope exceeded512"
      | fuel+1 =>
        match e with
        | .forallE n ty b bi =>
          if removed.contains n then throwError "Derived premise remains public {n}"
          withLocalDecl n bi ty fun x => do
            logInfo m!"FEIT_NEW_FIELD_DOMAIN {count} {n}: {ty}"
            visit fuel (b.instantiate1 x)
              (if bi == .instImplicit then xs else xs.push (n,x)) (count+1)
              (if bi == .instImplicit then ordinary else ordinary+1)
        | .mdata _ b => visit fuel b xs count ordinary
        | .letE .. => throwError "Unexpected new field outer let"
        | _ =>
          unless count == 277 && ordinary == 248 do throwError "Unexpected new field telescope counts {count}/{ordinary}"
          for n in added do
            unless (xs.filter (fun pair => pair.1 == n)).size == 1 do throwError "Added original input missing/duplicated {n}"
          let p ← mkConstWithFreshMVarLevels parent
          parentInputs 512 (← inferType p) e xs #[] 0 0
    visit 512 (← getConstInfo target).type #[] 0 0

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0OrderedSpinProjectionR69
    let cachedNS := `Feit.OddDOriginalY1NaturalInverterR67
    let cached := Lean.mkPrivateNameCore cachedNS (cachedNS ++ `reflection_word_apply)
    let pairs := #[(ns ++ `original_y0_ordered_spin_given_field_le,
        #[ns ++ `original_ordered_spin_projection, ns ++ `original_finite_centre_words,
          `Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le]),
      (ns ++ `original_ordered_spin_projection, #[cached]),
      (ns ++ `original_finite_centre_words, #[`Feit.OddDOriginalY0FixedCentreR67.original_four_centre_words])]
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
        unless found.contains n do throwError "Required direct edge absent-or-cut {target}->{n}; popped={popped}; pending={pending.size}"
      logInfo m!"FEIT_PROVIDER_EDGES {target}: {found}; popped={popped}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalY0OrderedSpinProjectionR69
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing inventory module"
  let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing inventory data"
  let mut count : Nat := 0
  for declaration in data.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module VALUE contains placeholder/free variable {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Mandatory stored value missing {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName} count={count}"

end Feit.Resume69OddDOriginalY0OrderedSpinProjectionOwnR69
