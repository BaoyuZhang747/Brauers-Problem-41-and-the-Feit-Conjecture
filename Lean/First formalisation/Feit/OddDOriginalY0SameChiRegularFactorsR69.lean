import Feit.OddDOriginalY0CanonicalBetaFieldR67
import Feit.OddDOriginalY0OrderedSpinProjectionR69
import Feit.OddDOriginalY0CharacterFixedFactorsR69
import Feit.OddDOriginalRegularPairFactorizationR69

/-! The original y=0 SAME prescribed character and canonical beta, with an
actual character-fixed regular-times-pair factorization at its selected g.
The two former A5 outcomes are derived from literal words and the natural
cover. The canonical-beta result is selected once. The standard pinned model,
actual rational chart and reference applicability remain explicit. This does
not replace regular G by inner N, nor complete the final matched selector. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators Matrix
open Polynomial Module
namespace Feit.OddDOriginalY0SameChiRegularFactorsR69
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

/- These two short transport proofs are new source, taken from the failed
R67 draft as a template. No compiled failed declaration is invoked. -/
private theorem pair_member_after_conjugation
    {N : Type} [Group N] (U : Subgroup N) (theta : Irr U)
    (c a : MulAut N)
    (ha : a ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U theta) :
    c * a * c⁻¹ ∈ EmbeddedPairAutomorphismsR3.pairStabilizer
      (U.map c.toMonoidHom)
      (OddDOriginalY0GivenPairLineR66.conjugatedTheta c U theta) := by
  obtain ⟨hU, htheta⟩ :=
    (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff U theta a).mp ha
  let e : U ≃* U.map c.toMonoidHom := c.subgroupMap U
  let b : MulAut U := BKNT.restrictedAutomorphism U ⟨a, hU⟩
  apply EmbeddedPairAutomorphismsR3.mem_of_equiv
    (U.map c.toMonoidHom)
    (OddDOriginalY0GivenPairLineR66.conjugatedTheta c U theta)
    e theta ?_ (c * a * c⁻¹) b ?_ htheta
  · intro u
    change VirtualFiberProduct.pullbackIrr e.symm theta (e u) = theta u
    rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
  · intro u
    change c (a u.val) = c (a (c⁻¹ (c u.val)))
    rw [MulAut.inv_apply_self]

/-- Transport regular-times-pair factorization to the SAME g chosen by the
canonical-beta application. This does not replace G by N. -/
private theorem regular_pair_factorization_after_conjugation
    {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (U : Subgroup N) (theta : Irr U)
    (hfactor : ∀ a : MulAut N, ∃ g : G,
      ∃ b : EmbeddedPairAutomorphismsR3.pairStabilizer U theta,
        a = MulAut.conjNormal g * (b : MulAut N)) (g : G) :
    ∀ a : MulAut N, ∃ r : G,
      ∃ b : EmbeddedPairAutomorphismsR3.pairStabilizer
        (U.map (MulAut.conjNormal g).toMonoidHom)
        (OddDOriginalY0GivenPairLineR66.conjugatedTheta (MulAut.conjNormal g) U theta),
        a = MulAut.conjNormal r * (b : MulAut N) := by
  intro a
  let c : MulAut N := MulAut.conjNormal g
  obtain ⟨r, b, hb⟩ := hfactor (c⁻¹ * a * c)
  refine ⟨g * r * g⁻¹,
    ⟨c * (b : MulAut N) * c⁻¹,
      pair_member_after_conjugation U theta c b b.property⟩, ?_⟩
  have he : a = c * (MulAut.conjNormal r * (b : MulAut N)) * c⁻¹ := by
    rw [← hb]
    group
  rw [he]
  simp only [map_mul, map_inv]
  change c * (MulAut.conjNormal r * (b : MulAut N)) * c⁻¹ =
    (c * MulAut.conjNormal r * c⁻¹) * (c * (b : MulAut N) * c⁻¹)
  group


/-- Extend the exact selected canonical g/beta result using the original
base factorization and rho line. The public caller supplies all these proofs. -/
private theorem extend_same_selected_regular_factors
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
        beta.field = cyclotomicField p) :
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
            Irr.automorphism (bPair : MulAut N) chi = chi) := by
  refine Exists.elim hSelected ?_
  intro g hg
  refine ⟨g, hg.1, hg.2.1, ?_⟩
  refine Exists.elim hg.2.2 ?_
  intro beta hb
  refine ⟨beta, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.2.2, ?_⟩
  have hrhoG : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype)
        (U0.map (MulAut.conjNormal g).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal g) U0 theta0)) = 1 :=
    (OddDOriginalY0CommonClassR66.rho_projector_conjugate_finrank
      N rho U0 theta0 g).trans hrhoBase
  intro alpha
  obtain ⟨aReg, bPair, hFactorG⟩ :=
    regular_pair_factorization_after_conjugation N U0 theta0 hFactor g (alpha : MulAut N)
  refine ⟨aReg, bPair, hFactorG, ?_⟩
  have hAlpha : Irr.automorphism (alpha : MulAut N) chi = chi := hI alpha.property
  exact OddDOriginalY0CharacterFixedFactorsR69.character_fixed_factors
    N rho chi hchi _ _ hb.2.1 hrhoG hg.1 (alpha : MulAut N) hAlpha aReg bPair hFactorG


variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/- Exact original statement, isolated before the unchanged original proof. -/
private def original_same_chi_statement_closed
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

/- This is a statement-closure diagnostic, not a proof of the statement. -/
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let info ← getConstInfo ``original_same_chi_statement_closed
    let .defnInfo definition ← pure info
      | throwError "Original statement diagnostic is not a stored definition"
    let ty := info.type
    let value := definition.value
    logInfo m!"FEIT_SAME_CHI_STATEMENT_FLAGS typeSorry={ty.hasSorry} typeSynthetic={ty.hasSyntheticSorry} typeMVar={ty.hasMVar} typeFVar={ty.hasFVar} typeLoose={ty.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial original statement definition"
    for e in #[ty, value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Original statement TYPE or VALUE is not closed and clean"
      Meta.check e
    unless ← isDefEq (← inferType value) ty do
      throwError "Original statement VALUE has the wrong stored TYPE"
    logInfo "FEIT_SAME_CHI_STATEMENT_CLOSED_CHECK_PASS"

theorem original_y0_same_selected_character_regular_factorization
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
    (hNatParameter : toOriginalDual tNat = sDual) :
    original_same_chi_statement_closed
      (G := G) (Classes := Classes) (D := D) (A := A)
      (N := N) (chi := chi) (I := I) (hI := hI)
      (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
      (F := F) (sDual := sDual) (pDual := pDual) (hLang := hLang)
      (k := k) (reflection := reflection) (cParam := cParam) (hk2 := hk2)
      (hs4 := hs4) (hs2 := hs2) (p := p) (rankS := rankS)
      (KCharge := KCharge) (fCharge := fCharge) (zetaCharge := zetaCharge) (hPrimitiveCharge := hPrimitiveCharge)
      (hOddCharge := hOddCharge) (ACharge := ACharge) (HCharge := HCharge) (cliffCharge := cliffCharge)
      (hFaithfulCharge := hFaithfulCharge) (zDualCharge := zDualCharge) (hzDualCharge := hzDualCharge) (hScalarCharge := hScalarCharge)
      (bCharge := bCharge) (uPlusCharge := uPlusCharge) (uZeroCharge := uZeroCharge) (hLiftCharge := hLiftCharge)
      (hPlusSquareCharge := hPlusSquareCharge) (hZeroSquareCharge := hZeroSquareCharge) (hPlusZeroCharge := hPlusZeroCharge) (scalarFCharge := scalarFCharge)
      (PhiCharge := PhiCharge) (hIntertwineCharge := hIntertwineCharge) (hCoefficientsCharge := hCoefficientsCharge) (hFPlusCharge := hFPlusCharge)
      (hFZeroCharge := hFZeroCharge) (TCharge := TCharge) (tailCharge := tailCharge) (hLiteralTCharge := hLiteralTCharge)
      (hPlusTailCharge := hPlusTailCharge) (hZeroTailCharge := hZeroTailCharge) (hFTailCharge := hFTailCharge) (ECharge := ECharge)
      (JCharge := JCharge) (planeFactorsCharge := planeFactorsCharge) (hLiteralFactorsCharge := hLiteralFactorsCharge) (hPlusECharge := hPlusECharge)
      (hZeroECharge := hZeroECharge) (hPlusJCharge := hPlusJCharge) (hZeroJCharge := hZeroJCharge) (hFECharge := hFECharge)
      (hFJCharge := hFJCharge) (xCharge := xCharge) (piSCCharge := piSCCharge) (hPiScalarCharge := hPiScalarCharge)
      (FqBarCharge := FqBarCharge) (hCoverSquareCharge := hCoverSquareCharge) (hActualFCharge := hActualFCharge) (MCharge := MCharge)
      (firstCharge := firstCharge) (hZeroMCharge := hZeroMCharge) (hMWordCharge := hMWordCharge) (hMSquareCharge := hMSquareCharge)
      (hESquareCharge := hESquareCharge) (hJSquareCharge := hJSquareCharge) (hMMCharge := hMMCharge) (hEECharge := hEECharge)
      (hJJCharge := hJJCharge) (hEJCharge := hEJCharge) (hMECharge := hMECharge) (hMJCharge := hMJCharge)
      (hPlusMCharge := hPlusMCharge) (bPrimeCharge := bPrimeCharge) (hPrimeCharge := hPrimeCharge) (hReflectionCharge := hReflectionCharge)
      (pairCharge := pairCharge) (hDualityCharge := hDualityCharge) (Dtilde := Dtilde) (Ftilde := Ftilde)
      (q := q) (hfixedLift := hfixedLift) (hkernelCentral := hkernelCentral) (sTilde := sTilde)
      (hqs := hqs) (hFsTilde := hFsTilde) (R := R) (hR := hR)
      (hcommon := hcommon) (T := T) (hsT := hsT) (hkernelT := hkernelT)
      (isMaxSplit := isMaxSplit) (hT := hT) (hTtransport := hTtransport) (hGM := hGM)
      (LabelO := LabelO) (LabelJ := LabelJ) (HO := HO) (HJ := HJ)
      (orthogonal := orthogonal) (typeA := typeA) (hOrthogonal := hOrthogonal) (hTypeA := hTypeA)
      (graph := graph) (graphGroup := graphGroup) (hGraph := hGraph) (dual := dual)
      (hDual := hDual) (cusp := cusp) (staircase := staircase) (hCuspGraph := hCuspGraph)
      (hCuspRat := hCuspRat) (hStaircaseRat := hStaircaseRat) (coefficientO := coefficientO) (coefficientJ := coefficientJ)
      (coefficientTuple := coefficientTuple) (hCoefficientO := hCoefficientO) (hCoefficientJ := hCoefficientJ) (hCoefficientTuple := hCoefficientTuple)
      (transport := transport) (hTransport := hTransport) (lineEquiv := lineEquiv) (character := character)
      (hG := hG) (hN := hN) (hcomplex := hcomplex) (hSV := hSV)
      (hConjugation := hConjugation) (hCentral := hCentral) (rho := rho) (hrho := hrho)
      (rClass := rClass) (hr := hr) (Ac := Ac) (pc := pc)
      (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR) (hs := hs) (D1 := D1)
      (D2 := D2) (DA := DA) (OG := OG) (OH := OH)
      (O1 := O1) (O2 := O2) (factorsG := factorsG) (factorsH := factorsH)
      (c1 := c1) (c2 := c2) (num := num) (den := den)
      (hookA := hookA) (hCusp1 := hCusp1) (hCusp2 := hCusp2) (hHook := hHook)
      (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
      (hJordan := hJordan) (hUN := hUN) (hchi := hchi) (Fq := Fq)
      (psi := psi) (hpsi := hpsi) (dim := dim) (pi := pi)
      (X := X) (hTrace := hTrace) (VDual := VDual) (VPrimal := VPrimal)
      (QDual := QDual) (QPrimal := QPrimal) (BDual := BDual) (BPrimal := BPrimal)
      (SODual := SODual) (SOPrimal := SOPrimal) (dualCover := dualCover) (toOriginalDual := toOriginalDual)
      (hNaturalDualSquare := hNaturalDualSquare) (HPrimal := HPrimal) (APrimal := APrimal) (cliffPrimal := cliffPrimal)
      (hCliffPrimal := hCliffPrimal) (primalCover := primalCover) (iN := iN) (hInjectiveN := hInjectiveN)
      (FPrimal := FPrimal) (hFixedPointsN := hFixedPointsN) (iNZ := iNZ) (hCentreInclusion := hCentreInclusion)
      (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal)
      (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume) (scalarInclusion := scalarInclusion) (BTrace := BTrace)
      (hNaturalTrace := hNaturalTrace) (FZCharge := FZCharge) (hCentralFrobenius := hCentralFrobenius) (rootFDual := rootFDual)
      (rootFPrimal := rootFPrimal) (hRootFDual := hRootFDual) (hRootFPrimal := hRootFPrimal) (hRootFAdjoint := hRootFAdjoint)
      (finitePair := finitePair) (hPairDescent := hPairDescent) (hCanonicalPairing := hCanonicalPairing) (BNat := BNat)
      (hNatSquare := hNatSquare) (hNatAnti := hNatAnti) (reflectionNat := reflectionNat) (hReflectionNat := hReflectionNat)
      (hEvenWordNat := hEvenWordNat) (hMNat := hMNat) (hENat := hENat) (hJNat := hJNat)
      (tNat := tNat) (hNatPlus := hNatPlus) (hNatMinus := hNatMinus) (hNatE := hNatE)
      (hNatJ := hNatJ) (hNatParameter := hNatParameter) := by
  unfold original_same_chi_statement_closed
  intro hClass chosen U0 theta0 eN algFK algicFK hScalarAlgebra perfectN simpleN
    JChain fintypeChain decChain lengths coeff hcoeff hodd hchainDim hchainMult C indexChart
    chart piF BChain Pbar Ubar piK hNaturalChain hChainGram rootCount xRoot yRoot rootScale
    hroot hRadical hShift hcentre algClosed algebraPK towerPFK
    hpPrimal hfPrimal hCardPrimal TReg HStandard commT groupStandard
    sigmaPrime hSigmaPrime phiPinned graphPinned hPinnedCommute hPinnedGraphTwo primalTwist
    piStandard ePin Cpin Qpin Bstandard hPrimeNatural hGraphNatural hPinnedCover hPinnedGram
    hStandardPrime hGraphGram hGraphDet hGraphSquare hGraphPrime hPinnedBasis
    jReg FTReg FZPrimal hFZPrimal hjFReg hPinnedF modelReg hNmodel hjReg hModelInclusion
    hNaturalKernel hGeometricOnto hLangTReg hStandardGLS
  have hn : 5 ≤ 2 * rankS ^ 2 + cParam := by
    have hmul := Nat.mul_le_mul hs hs
    nlinarith
  have hCentreWords := OddDOriginalY0OrderedSpinProjectionR69.original_finite_centre_words
    (hn := le_trans (by decide : 2 ≤ 5) hn) (Q := QPrimal) (B := BPrimal) (SO := SOPrimal)
    (cliffPrimal := cliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (iNZ := iNZ)
    (hCentreInclusion := hCentreInclusion) (z0 := z0) (omega := omega)
    (hz02 := hz02) (hz0ne := hz0ne) (hPrimalScalar := hPrimalScalar)
    (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit)
    (hPrimalOrthogonal := hPrimalOrthogonal) (volumeCoeff := volumeCoeff)
    (hPrimalVolume := hPrimalVolume) (zeta := zetaCharge) (hZeta := hPrimitiveCharge)
  have hTword : cliffCharge TCharge =
      (List.ofFn (fun i => dualCover.iota (BNat (.inl (i, true))))).prod := by
    calc
      cliffCharge TCharge = uZeroCharge * tailCharge.prod := hLiteralTCharge
      _ = (List.ofFn MCharge).prod := hMWordCharge.symm
      _ = (List.ofFn (fun i => dualCover.iota (BNat (.inl (i, true))))).prod :=
        congrArg (fun f => (List.ofFn f).prod) (funext hMNat)
  have hRword : ∀ j, cliffCharge (planeFactorsCharge j) =
      algebraMap KCharge ACharge ((zetaCharge + zetaCharge⁻¹)⁻¹) *
        (1 + dualCover.iota (BNat (.inr (j, false))) * dualCover.iota (BNat (.inr (j, true)))) := by
    intro j
    simpa only [hENat j, hJNat j] using hLiteralFactorsCharge j
  have hProjectionCharge := (OddDOriginalY0OrderedSpinProjectionR69.original_ordered_spin_projection
    (s := rankS) (c := cParam) (B := BNat)
    (iota := dualCover.iota) (hiota := dualCover.iota_injective)
    (hSquare := hNatSquare) (hAnti := hNatAnti)
    (cliff := cliffCharge) (SO := SODual) (natural := dualCover.natural)
    (hNatural := dualCover.vector_action) (reflection := reflectionNat)
    (hReflection := hReflectionNat) (hEvenWord := hEvenWordNat)
    (T := TCharge) (R := planeFactorsCharge) (zeta := zetaCharge) (hZeta := hPrimitiveCharge)
    (hT := hTword) (hR := hRword) (tNat := tNat)
    (hPlus := hNatPlus) (hMinus := hNatMinus) (hE := hNatE) (hJ := hNatJ)
    (pi := toOriginalDual) (piSC := piSCCharge) (hSquarePi := hNaturalDualSquare)
    (sDual := sDual) (hParameter := hNatParameter)).2
  have htwo : (2 : Fq) ≠ 0 := cachedTwoNonzero scalarInclusion zetaCharge hPrimitiveCharge
  have hTrace0 (u : U0) : theta0 u = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
      (X chosen * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (pi u.val).val))) := by
    let v := (Subgroup.subgroupOfEquivOfLe (hUN chosen)) u
    exact (VirtualFiberProduct.pullbackIrr_apply
      (Subgroup.subgroupOfEquivOfLe (hUN chosen)) (theta chosen) u).trans
      ((hTheta chosen v).trans (hTrace chosen v))
  have hFactor : ∀ alpha : MulAut N, ∃ aReg : G,
      ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0,
        alpha = MulAut.conjNormal aReg * (bPair : MulAut N) :=
    OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization
    N p iN hInjectiveN FPrimal hFixedPointsN iNZ hCentreInclusion U0 theta0
    dim pi (X chosen) psi hTrace0 htwo (2 * rankS ^ 2 + cParam) fCharge hn
    lengths coeff hcoeff hodd hchainDim C indexChart
    Pbar Ubar piK rootCount xRoot yRoot rootScale hroot hRadical hShift
    hpPrimal hfPrimal hCardPrimal TReg HStandard sigmaPrime hSigmaPrime
    phiPinned graphPinned hPinnedCommute hPinnedGraphTwo primalTwist
    piStandard ePin Cpin Qpin Bstandard hPrimeNatural hGraphNatural hPinnedCover
    hPinnedGram hStandardPrime hGraphGram hGraphDet hGraphSquare hGraphPrime hPinnedBasis
    jReg FTReg FZPrimal hFZPrimal hjFReg hPinnedF modelReg hNmodel hjReg hModelInclusion
    hNaturalKernel hGeometricOnto hLangTReg hStandardGLS
  have hParent :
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
        beta.field = cyclotomicField p :=
    OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
    (G := G) (Classes := Classes) (D := D) (A := A) (N := N)
    (chi := chi) (z0 := z0) (omega := omega) (hz02 := hz02) (hz0ne := hz0ne)
    (F := F) (sDual := sDual) (pDual := pDual) (hLang := hLang) (k := k)
    (reflection := reflection) (cParam := cParam) (hk2 := hk2) (hs4 := hs4) (hs2 := hs2)
    (hCentreWords := hCentreWords) (p := p) (rankS := rankS) (KCharge := KCharge) (fCharge := fCharge)
    (zetaCharge := zetaCharge) (hPrimitiveCharge := hPrimitiveCharge) (hOddCharge := hOddCharge) (ACharge := ACharge) (HCharge := HCharge)
    (cliffCharge := cliffCharge) (hFaithfulCharge := hFaithfulCharge) (zDualCharge := zDualCharge) (hzDualCharge := hzDualCharge) (hScalarCharge := hScalarCharge)
    (bCharge := bCharge) (uPlusCharge := uPlusCharge) (uZeroCharge := uZeroCharge) (hLiftCharge := hLiftCharge) (hPlusSquareCharge := hPlusSquareCharge)
    (hZeroSquareCharge := hZeroSquareCharge) (hPlusZeroCharge := hPlusZeroCharge) (scalarFCharge := scalarFCharge) (PhiCharge := PhiCharge) (hIntertwineCharge := hIntertwineCharge)
    (hCoefficientsCharge := hCoefficientsCharge) (hFPlusCharge := hFPlusCharge) (hFZeroCharge := hFZeroCharge) (TCharge := TCharge) (tailCharge := tailCharge)
    (hLiteralTCharge := hLiteralTCharge) (hPlusTailCharge := hPlusTailCharge) (hZeroTailCharge := hZeroTailCharge) (hFTailCharge := hFTailCharge) (ECharge := ECharge)
    (JCharge := JCharge) (planeFactorsCharge := planeFactorsCharge) (hLiteralFactorsCharge := hLiteralFactorsCharge) (hPlusECharge := hPlusECharge) (hZeroECharge := hZeroECharge)
    (hPlusJCharge := hPlusJCharge) (hZeroJCharge := hZeroJCharge) (hFECharge := hFECharge) (hFJCharge := hFJCharge) (xCharge := xCharge)
    (piSCCharge := piSCCharge) (hPiScalarCharge := hPiScalarCharge) (FqBarCharge := FqBarCharge) (hCoverSquareCharge := hCoverSquareCharge) (hProjectionCharge := hProjectionCharge)
    (hActualFCharge := hActualFCharge) (MCharge := MCharge) (firstCharge := firstCharge) (hZeroMCharge := hZeroMCharge) (hMWordCharge := hMWordCharge)
    (hMSquareCharge := hMSquareCharge) (hESquareCharge := hESquareCharge) (hJSquareCharge := hJSquareCharge) (hMMCharge := hMMCharge) (hEECharge := hEECharge)
    (hJJCharge := hJJCharge) (hEJCharge := hEJCharge) (hMECharge := hMECharge) (hMJCharge := hMJCharge) (hPlusMCharge := hPlusMCharge)
    (bPrimeCharge := bPrimeCharge) (hPrimeCharge := hPrimeCharge) (hReflectionCharge := hReflectionCharge) (pairCharge := pairCharge) (hDualityCharge := hDualityCharge)
    (Dtilde := Dtilde) (Ftilde := Ftilde) (q := q) (hfixedLift := hfixedLift) (hkernelCentral := hkernelCentral)
    (sTilde := sTilde) (hqs := hqs) (hFsTilde := hFsTilde) (R := R) (hR := hR)
    (hcommon := hcommon) (T := T) (hsT := hsT) (hkernelT := hkernelT) (isMaxSplit := isMaxSplit)
    (hT := hT) (hTtransport := hTtransport) (hGM := hGM) (LabelO := LabelO) (LabelJ := LabelJ)
    (HO := HO) (HJ := HJ) (orthogonal := orthogonal) (typeA := typeA) (hOrthogonal := hOrthogonal)
    (hTypeA := hTypeA) (graph := graph) (graphGroup := graphGroup) (hGraph := hGraph) (dual := dual)
    (hDual := hDual) (cusp := cusp) (staircase := staircase) (hCuspGraph := hCuspGraph) (hCuspRat := hCuspRat)
    (hStaircaseRat := hStaircaseRat) (coefficientO := coefficientO) (coefficientJ := coefficientJ) (coefficientTuple := coefficientTuple) (hCoefficientO := hCoefficientO)
    (hCoefficientJ := hCoefficientJ) (hCoefficientTuple := hCoefficientTuple) (transport := transport) (hTransport := hTransport) (lineEquiv := lineEquiv)
    (character := character) (hG := hG) (hN := hN) (hcomplex := hcomplex) (hSV := hSV)
    (hConjugation := hConjugation) (hCentral := hCentral) (rho := rho) (hrho := hrho) (rClass := rClass)
    (hr := hr) (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc)
    (c0 := c0) (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor)
    (hY := hY) (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR) (hs := hs) (D1 := D1) (D2 := D2)
    (DA := DA) (OG := OG) (OH := OH) (O1 := O1) (O2 := O2)
    (factorsG := factorsG) (factorsH := factorsH) (c1 := c1) (c2 := c2) (num := num)
    (den := den) (hookA := hookA) (hCusp1 := hCusp1) (hCusp2 := hCusp2) (hHook := hHook)
    (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
    (hUN := hUN) (hchi := hchi) (Fq := Fq) (psi := psi) (hpsi := hpsi)
    (dim := dim) (pi := pi) (X := X) (hTrace := hTrace) (VDual := VDual)
    (VPrimal := VPrimal) (QDual := QDual) (QPrimal := QPrimal) (BDual := BDual) (BPrimal := BPrimal)
    (SODual := SODual) (SOPrimal := SOPrimal) (dualCover := dualCover) (toOriginalDual := toOriginalDual) (hNaturalDualSquare := hNaturalDualSquare)
    (HPrimal := HPrimal) (APrimal := APrimal) (cliffPrimal := cliffPrimal) (hCliffPrimal := hCliffPrimal) (primalCover := primalCover)
    (iN := iN) (hInjectiveN := hInjectiveN) (FPrimal := FPrimal) (hFixedPointsN := hFixedPointsN) (iNZ := iNZ)
    (hCentreInclusion := hCentreInclusion) (hPrimalScalar := hPrimalScalar) (EPrimal := EPrimal) (hPrimalUnit := hPrimalUnit) (hPrimalOrthogonal := hPrimalOrthogonal)
    (volumeCoeff := volumeCoeff) (hPrimalVolume := hPrimalVolume) (scalarInclusion := scalarInclusion) (BTrace := BTrace) (hNaturalTrace := hNaturalTrace)
    (FZCharge := FZCharge) (hCentralFrobenius := hCentralFrobenius) (rootFDual := rootFDual) (rootFPrimal := rootFPrimal) (hRootFDual := hRootFDual)
    (hRootFPrimal := hRootFPrimal) (hRootFAdjoint := hRootFAdjoint) (finitePair := finitePair) (hPairDescent := hPairDescent) (hCanonicalPairing := hCanonicalPairing)
    (hScalarAlgebra := hScalarAlgebra) (JChain := JChain) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
    (hodd := hodd) (hchainDim := hchainDim) (hchainMult := hchainMult) (C := C) (indexChart := indexChart)
    (Pbar := Pbar) (Ubar := Ubar) (piK := piK) (hNaturalChain := hNaturalChain) (hChainGram := hChainGram)
    (rootCount := rootCount) (xRoot := xRoot) (yRoot := yRoot) (rootScale := rootScale) (hroot := hroot)
    (hRadical := hRadical) (hShift := hShift) (hcentre := hcentre)
  have hrhoBase : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U0 theta0) = 1 :=
    (OddDOriginalSubgroupProjectorTransportR65.finrank_space_eq
      rho.realization.representation N (U chosen) (hUN chosen) (theta chosen)).trans hParent.1
  exact And.intro hParent.1 (And.intro hParent.2.1
    (extend_same_selected_regular_factors N rho chi hchi U0 theta0 p I hI
      hrhoBase hFactor hParent.2.2))

end Feit.OddDOriginalY0SameChiRegularFactorsR69
