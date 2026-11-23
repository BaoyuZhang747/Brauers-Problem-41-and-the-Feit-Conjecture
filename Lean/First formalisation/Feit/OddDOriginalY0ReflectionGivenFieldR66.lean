import Feit.OddDOriginalY0ProductGivenFieldR66
import Feit.OddDOriginalY0ReflectionFactorActionsR66
import Mathlib.Data.List.OfFn

/-! The SAME prescribed y0 character field bound from the actual two-vector
reflection and positive Frobenius calculation. The component, ordered plane
list and three residue parameters are constructed from the SAME b, p, rankS
and cParam; the five factor-action assumptions are removed.

All original canonical, Taylor, trace, centre-word, torus and pairing domains
remain explicit. In particular the literal Spin T/R/S membership/projection,
actual rational-model/cover/component identification (A1/A4), and canonical
root-coordinate/GM pairing (A5-A6) are not supplied by this thin application.
The original k:A remains distinct from the conjugation action on HCharge.
Historical collective acceptance does not complete those native deductions.
This source reuses the passed field proof; it contains only the reflection
application, two indexed-list conversions and the final field call. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Polynomial
namespace Feit.OddDOriginalY0ReflectionGivenFieldR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- Apply the passed original field endpoint after deriving its five factor
actions from the SAME two-vector reflection and positive scalar Frobenius. -/
theorem original_y0_reflection_given_field_le
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D) (hFs : F sDual = sDual)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (gDual reflection : D) (cParam : ℕ)
    (hk2 : k ^ 2 = 1)
    (hinverts : 0 < cParam → reflection * sDual * reflection⁻¹ = sDual⁻¹)
    (hgcentral : Commute gDual sDual)
    (hcomponentR : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F reflection * reflection⁻¹ → pDual d = 1)
    (hcomponentGR : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F (gDual * reflection) * (gDual * reflection)⁻¹ →
        pDual d = 1)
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
  have hReflection := OddDOriginalY0ReflectionFactorActionsR66.original_reflection_factor_actions
      (K := KCharge) (A := ACharge) (H := HCharge)
      p fCharge zetaCharge hPrimitiveCharge hOddCharge cliffCharge hFaithfulCharge
      zDualCharge hScalarCharge rankS bCharge uPlusCharge uZeroCharge hLiftCharge
      hPlusSquareCharge hZeroSquareCharge hPlusZeroCharge scalarFCharge PhiCharge
      hIntertwineCharge hCoefficientsCharge hFPlusCharge hFZeroCharge tailCharge TCharge
      hLiteralTCharge hPlusTailCharge hZeroTailCharge hFTailCharge cParam ECharge JCharge
      planeFactorsCharge hLiteralFactorsCharge hPlusECharge hZeroECharge hPlusJCharge
      hZeroJCharge hFECharge hFJCharge
  have hListComponent : ∀ v ∈ List.ofFn planeFactorsCharge,
      (MulAut.conj bCharge) v = v :=
    List.forall_mem_ofFn_iff.mpr hReflection.2.2.1
  have hListFrobenius : ∀ v ∈ List.ofFn planeFactorsCharge,
      scalarFCharge v = (zDualCharge : HCharge) ^
        (((p ^ fCharge) * (p ^ fCharge) - 1) / 8 % 2) * v :=
    List.forall_mem_ofFn_iff.mpr hReflection.2.2.2.2.1
  exact OddDOriginalY0ProductGivenFieldR66.original_y0_product_given_field_le
    (G := G) (Classes := Classes)
    (D := D) (A := A)
    (N := N) (chi := chi)
    (z0 := z0) (omega := omega)
    (hz02 := hz02) (hz0ne := hz0ne)
    (F := F) (sDual := sDual)
    (hFs := hFs) (pDual := pDual)
    (hLang := hLang) (k := k)
    (gDual := gDual) (reflection := reflection)
    (cParam := cParam) (hk2 := hk2)
    (hinverts := hinverts) (hgcentral := hgcentral)
    (hcomponentR := hcomponentR) (hcomponentGR := hcomponentGR)
    (hs4 := hs4) (hs2 := hs2)
    (hCentreWords := hCentreWords) (HCharge := HCharge)
    (zDualCharge := zDualCharge) (hzDualCharge := hzDualCharge)
    (TCharge := TCharge) (factorsCharge := List.ofFn planeFactorsCharge)
    (componentCharge := MulAut.conj bCharge) (scalarFCharge := scalarFCharge)
    (ell2Charge := (((p ^ fCharge) * (p ^ fCharge) - 1) / 8) % 2) (xCharge := xCharge)
    (aCharge := rankS ^ 2) (rCharge := ((p ^ fCharge - 1) / 2) % 2)
    (hFixCharge := hReflection.1) (hTCharge := hReflection.2.1)
    (hFactorsCharge := hListComponent) (hScalarTCharge := hReflection.2.2.2.1)
    (hScalarFactorsCharge := hListFrobenius) (pairCharge := pairCharge)
    (nCharge := nCharge) (coordIndex := coordIndex)
    (hCoordZeroCharge := hCoordZeroCharge) (hCoordOmegaCharge := hCoordOmegaCharge)
    (hDualityCharge := hDualityCharge) (Dtilde := Dtilde)
    (Ftilde := Ftilde) (q := q)
    (hfixedLift := hfixedLift) (hkernelCentral := hkernelCentral)
    (sTilde := sTilde) (hqs := hqs)
    (hFsTilde := hFsTilde) (R := R)
    (hR := hR) (hcommon := hcommon)
    (T := T) (hsT := hsT)
    (hkernelT := hkernelT) (isMaxSplit := isMaxSplit)
    (hT := hT) (hTtransport := hTtransport)
    (hGM := hGM) (LabelO := LabelO)
    (LabelJ := LabelJ) (HO := HO)
    (HJ := HJ) (orthogonal := orthogonal)
    (typeA := typeA) (hOrthogonal := hOrthogonal)
    (hTypeA := hTypeA) (graph := graph)
    (graphGroup := graphGroup) (hGraph := hGraph)
    (dual := dual) (hDual := hDual)
    (cusp := cusp) (staircase := staircase)
    (hCuspGraph := hCuspGraph) (hCuspRat := hCuspRat)
    (hStaircaseRat := hStaircaseRat) (coefficientO := coefficientO)
    (coefficientJ := coefficientJ) (coefficientTuple := coefficientTuple)
    (hCoefficientO := hCoefficientO) (hCoefficientJ := hCoefficientJ)
    (hCoefficientTuple := hCoefficientTuple) (transport := transport)
    (hTransport := hTransport) (lineEquiv := lineEquiv)
    (character := character) (hG := hG)
    (hN := hN) (hcomplex := hcomplex)
    (hSV := hSV) (hConjugation := hConjugation)
    (hCentral := hCentral) (rho := rho)
    (hrho := hrho) (rClass := rClass)
    (hr := hr) (rankS := rankS)
    (Ac := Ac) (pc := pc)
    (Fc := Fc) (hc := hc)
    (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y)
    (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta)
    (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (D1 := D1)
    (D2 := D2) (DA := DA)
    (OG := OG) (OH := OH)
    (O1 := O1) (O2 := O2)
    (factorsG := factorsG) (factorsH := factorsH)
    (c1 := c1) (c2 := c2)
    (num := num) (den := den)
    (hookA := hookA) (hCusp1 := hCusp1)
    (hCusp2 := hCusp2) (hHook := hHook)
    (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH)
    (hJordan := hJordan) (hUN := hUN)
    (hchi := hchi) (p := p)
    (Fq := Fq) (psi := psi)
    (hpsi := hpsi) (dim := dim)
    (pi := pi) (X := X)
    (hTrace := hTrace)

end Feit.OddDOriginalY0ReflectionGivenFieldR66
