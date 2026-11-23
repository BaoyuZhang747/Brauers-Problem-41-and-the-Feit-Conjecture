import Feit.OddDOriginalY0PositiveCoverGivenFieldR66
import Feit.OddDOriginalY0RationalInverterR66

/-! The SAME prescribed y0 field bound using only its literal rational
reflection. The unused alternate-inverter inputs gDual, hgcentral and
hcomponentGR are absent from the public original interface.

The general field engine is applied with an internal auxiliary g = 1.
Its commuting and component obligations are proved, the latter from the
derived F-fixed reflection. This does not identify the manuscript component
representative with 1. SAME chi/F/sDual/reflection and all actual indexed
word, cover, selected-lift, pairing/GM and trace domains remain explicit.
Projected positive-F fixedness is not Spin F0 fixedness. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Polynomial
namespace Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- Derive the literal rational reflection and use the y0 field engine
without any supplied alternate-inverter data. -/
theorem original_y0_reflection_only_given_field_le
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
    (hCentreWords : ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b)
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
    (hProjectionCharge : piSCCharge (TCharge * (List.ofFn planeFactorsCharge).prod) = sDual)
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
    (nCharge : ℕ) (coordIndex : Fin nCharge)
    (hCoordZeroCharge : (pairCharge zDualCharge z0 : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single coordIndex (1 : ℝ)) ⬝ᵥ (Pi.single coordIndex (1 : ℝ)) : ℝ) : ℂ)))
    (hCoordOmegaCharge : (pairCharge zDualCharge omega : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single coordIndex (1 : ℝ)) ⬝ᵥ (fun _ : Fin nCharge => (1 / 2 : ℝ)) : ℝ) : ℂ)))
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
          ((pi ⟨x.val, hUN cl x.property⟩).val))))) :
    chi.field ≤ cyclotomicField p := by
  have hBIndexedCharge : cliffCharge bCharge = uPlusCharge * MCharge firstCharge :=
    hLiftCharge.trans (congrArg (fun v => uPlusCharge * v) hZeroMCharge)
  have hTIndexedCharge : cliffCharge TCharge = (List.ofFn MCharge).prod :=
    hLiteralTCharge.trans hMWordCharge.symm
  have hInverter :=
    OddDOriginalY0RationalInverterR66.original_y0_rational_inverter
      (K := KCharge)
      (p := p)
      (f := fCharge)
      (ζ := zetaCharge)
      (hζ := hPrimitiveCharge)
      (hq := hOddCharge)
      (A := ACharge)
      (H := HCharge)
      (cliff := cliffCharge)
      (hCliff := hFaithfulCharge)
      (zDual := zDualCharge)
      (hScalar := hScalarCharge)
      (s := rankS)
      (c := cParam)
      (first := firstCharge)
      (uPlus := uPlusCharge)
      (M := MCharge)
      (E := ECharge)
      (J := JCharge)
      (hPlusSquare := hPlusSquareCharge)
      (hMSquare := hMSquareCharge)
      (hESquare := hESquareCharge)
      (hJSquare := hJSquareCharge)
      (hMM := hMMCharge)
      (hEE := hEECharge)
      (hJJ := hJJCharge)
      (hEJ := hEJCharge)
      (hME := hMECharge)
      (hMJ := hMJCharge)
      (hPlusM := hPlusMCharge)
      (hPlusE := hPlusECharge)
      (hPlusJ := hPlusJCharge)
      (b := bCharge)
      (T := TCharge)
      (bPrime := bPrimeCharge)
      (R := planeFactorsCharge)
      (hB := hBIndexedCharge)
      (hT := hTIndexedCharge)
      (hPrime := hPrimeCharge)
      (hFactor := hLiteralFactorsCharge)
      (Fq := scalarFCharge)
      (Phi := PhiCharge)
      (hIntertwine := hIntertwineCharge)
      (hFPlus := hFPlusCharge)
      (hFJ := hFJCharge)
      (D := D)
      (piSC := piSCCharge)
      (hPiScalar := hPiScalarCharge)
      (FqBar := FqBarCharge)
      (hCoverSquare := hCoverSquareCharge)
      (x := xCharge)
      (F := F)
      (sDual := sDual)
      (hProjection := hProjectionCharge)
      (hActualF := hActualFCharge)
  have hReflectionFixed : F reflection = reflection := by
    rw [hReflectionCharge]
    exact hInverter.2.2.1
  have hInvertsDerived : 0 < cParam → reflection * sDual * reflection⁻¹ = sDual⁻¹ := by
    intro _
    rw [hReflectionCharge]
    exact hInverter.2.2.2
  have hComponentRDerived : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F reflection * reflection⁻¹ → pDual d = 1 := by
    intro d hd
    have hdval : (d : D) = 1 := by
      simpa only [hReflectionFixed, mul_inv_cancel] using hd
    have hdOne : d = 1 := Subtype.ext hdval
    rw [hdOne, map_one]
  have hAuxiliaryCentral : Commute (1 : D) sDual := Commute.one_left sDual
  have hAuxiliaryComponent : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F ((1 : D) * reflection) * ((1 : D) * reflection)⁻¹ →
        pDual d = 1 := by
    intro d hd
    apply hComponentRDerived d
    simpa only [one_mul] using hd
  exact OddDOriginalY0PositiveCoverGivenFieldR66.original_y0_positive_cover_given_field_le
    (G := G)
    (Classes := Classes)
    (D := D)
    (A := A)
    (N := N)
    (chi := chi)
    (z0 := z0)
    (omega := omega)
    (hz02 := hz02)
    (hz0ne := hz0ne)
    (F := F)
    (sDual := sDual)
    (pDual := pDual)
    (hLang := hLang)
    (k := k)
    (gDual := (1 : D))
    (reflection := reflection)
    (cParam := cParam)
    (hk2 := hk2)
    (hinverts := hInvertsDerived)
    (hgcentral := hAuxiliaryCentral)
    (hcomponentR := hComponentRDerived)
    (hcomponentGR := hAuxiliaryComponent)
    (hs4 := hs4)
    (hs2 := hs2)
    (hCentreWords := hCentreWords)
    (HCharge := HCharge)
    (zDualCharge := zDualCharge)
    (hzDualCharge := hzDualCharge)
    (TCharge := TCharge)
    (scalarFCharge := scalarFCharge)
    (xCharge := xCharge)
    (pairCharge := pairCharge)
    (nCharge := nCharge)
    (coordIndex := coordIndex)
    (hCoordZeroCharge := hCoordZeroCharge)
    (hCoordOmegaCharge := hCoordOmegaCharge)
    (hDualityCharge := hDualityCharge)
    (Dtilde := Dtilde)
    (Ftilde := Ftilde)
    (q := q)
    (hfixedLift := hfixedLift)
    (hkernelCentral := hkernelCentral)
    (sTilde := sTilde)
    (hqs := hqs)
    (hFsTilde := hFsTilde)
    (R := R)
    (hR := hR)
    (hcommon := hcommon)
    (T := T)
    (hsT := hsT)
    (hkernelT := hkernelT)
    (isMaxSplit := isMaxSplit)
    (hT := hT)
    (hTtransport := hTtransport)
    (hGM := hGM)
    (LabelO := LabelO)
    (LabelJ := LabelJ)
    (HO := HO)
    (HJ := HJ)
    (orthogonal := orthogonal)
    (typeA := typeA)
    (hOrthogonal := hOrthogonal)
    (hTypeA := hTypeA)
    (graph := graph)
    (graphGroup := graphGroup)
    (hGraph := hGraph)
    (dual := dual)
    (hDual := hDual)
    (cusp := cusp)
    (staircase := staircase)
    (hCuspGraph := hCuspGraph)
    (hCuspRat := hCuspRat)
    (hStaircaseRat := hStaircaseRat)
    (coefficientO := coefficientO)
    (coefficientJ := coefficientJ)
    (coefficientTuple := coefficientTuple)
    (hCoefficientO := hCoefficientO)
    (hCoefficientJ := hCoefficientJ)
    (hCoefficientTuple := hCoefficientTuple)
    (transport := transport)
    (hTransport := hTransport)
    (lineEquiv := lineEquiv)
    (character := character)
    (hG := hG)
    (hN := hN)
    (hcomplex := hcomplex)
    (hSV := hSV)
    (hConjugation := hConjugation)
    (hCentral := hCentral)
    (rho := rho)
    (hrho := hrho)
    (rClass := rClass)
    (hr := hr)
    (rankS := rankS)
    (Ac := Ac)
    (pc := pc)
    (Fc := Fc)
    (hc := hc)
    (c0 := c0)
    (Drho := Drho)
    (Gamma := Gamma)
    (Y := Y)
    (hTaylor := hTaylor)
    (hY := hY)
    (U := U)
    (theta := theta)
    (ell := ell)
    (hTheta := hTheta)
    (opp := opp)
    (hGGGR := hGGGR)
    (hs := hs)
    (D1 := D1)
    (D2 := D2)
    (DA := DA)
    (OG := OG)
    (OH := OH)
    (O1 := O1)
    (O2 := O2)
    (factorsG := factorsG)
    (factorsH := factorsH)
    (c1 := c1)
    (c2 := c2)
    (num := num)
    (den := den)
    (hookA := hookA)
    (hCusp1 := hCusp1)
    (hCusp2 := hCusp2)
    (hHook := hHook)
    (hg := hg)
    (hh := hh)
    (hOG := hOG)
    (hOH := hOH)
    (hJordan := hJordan)
    (hUN := hUN)
    (hchi := hchi)
    (p := p)
    (Fq := Fq)
    (psi := psi)
    (hpsi := hpsi)
    (dim := dim)
    (pi := pi)
    (X := X)
    (hTrace := hTrace)
    (KCharge := KCharge)
    (ACharge := ACharge)
    (fCharge := fCharge)
    (zetaCharge := zetaCharge)
    (hPrimitiveCharge := hPrimitiveCharge)
    (hOddCharge := hOddCharge)
    (cliffCharge := cliffCharge)
    (hFaithfulCharge := hFaithfulCharge)
    (hScalarCharge := hScalarCharge)
    (bCharge := bCharge)
    (uPlusCharge := uPlusCharge)
    (uZeroCharge := uZeroCharge)
    (hLiftCharge := hLiftCharge)
    (hPlusSquareCharge := hPlusSquareCharge)
    (hZeroSquareCharge := hZeroSquareCharge)
    (hPlusZeroCharge := hPlusZeroCharge)
    (PhiCharge := PhiCharge)
    (hIntertwineCharge := hIntertwineCharge)
    (hCoefficientsCharge := hCoefficientsCharge)
    (hFPlusCharge := hFPlusCharge)
    (hFZeroCharge := hFZeroCharge)
    (tailCharge := tailCharge)
    (hLiteralTCharge := hLiteralTCharge)
    (hPlusTailCharge := hPlusTailCharge)
    (hZeroTailCharge := hZeroTailCharge)
    (hFTailCharge := hFTailCharge)
    (ECharge := ECharge)
    (JCharge := JCharge)
    (planeFactorsCharge := planeFactorsCharge)
    (hLiteralFactorsCharge := hLiteralFactorsCharge)
    (hPlusECharge := hPlusECharge)
    (hZeroECharge := hZeroECharge)
    (hPlusJCharge := hPlusJCharge)
    (hZeroJCharge := hZeroJCharge)
    (hFECharge := hFECharge)
    (hFJCharge := hFJCharge)
    (piSCCharge := piSCCharge)
    (hPiScalarCharge := hPiScalarCharge)
    (FqBarCharge := FqBarCharge)
    (hCoverSquareCharge := hCoverSquareCharge)
    (hProjectionCharge := hProjectionCharge)
    (hActualFCharge := hActualFCharge)

end Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67
