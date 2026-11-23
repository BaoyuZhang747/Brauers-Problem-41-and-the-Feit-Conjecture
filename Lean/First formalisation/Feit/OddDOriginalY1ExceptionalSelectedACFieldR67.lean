import Feit.OddDOriginalY1SelectedACExactFieldR67
import Feit.OddDOriginalY1ExceptionalVolumePacketR67

/-! Original exceptional odd-c/tau0 A/C exact field for the GIVEN chi.
Each export retains one selected separation result and all of its witnesses.
The same central-character-fixed packet is derived from the actual positive
Spin obstruction and finite pairing through the direct O × J canonical family.
The existing private central-anchor field calculation is reused unchanged.
Primal A/C applicability and every original cover/model/selected-lift input
remain explicit; c=0, CFp-CF4 upper containment and full actor are separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1ExceptionalSelectedACFieldR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2 OddDOriginalProjectorSeparationR54
open OddDOriginalY1NaturalInverterR67 OddDOriginalY0NaturalCoverPairingR67

local macro "cachedExactField" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedACExactFieldR67
    `Feit.OddDOriginalY1SelectedACExactFieldR67.same_central_anchor_exact_field)).raw⟩
local macro "cachedBetaProjectorValue" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedACUpperFieldR67
    `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_beta_projector_value)).raw⟩

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case A exact field for GIVEN chi and retained beta. -/
theorem same_selected_case_A_exceptional_exact_field (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : Subgroup N := (U selected.val).subgroupOf N;
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val);
  ∀ {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (U selected.val) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ)
  (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    (thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (U selected.val) N) Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  {A : Type} [Group A]
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  [hPerfect : Group.IsPerfect N] [hSimple : IsSimpleGroup (N ⧸ Subgroup.center N)]
  (hcentre : OriginalFiniteCentreInput p FH) (hpsi : psi ≠ 1)
  (n : ℕ) (hn : 5 ≤ n) (hChainDimension : ∑ v, lengths v = 2*n)
  (hBlockMultiplicity : ∀ d, (Finset.univ.filter (fun v => lengths v = d)).card ≤ 2)
  (hX : Xmatrix = shiftOperator lengths Fq)
  (blockEnum : Fin (2*s) ≃ S)
  (hSquares : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths (blockEnum i) - 1) / 2))
  (caseSign : ZMod 2) (hCase : delta = fun _ => caseSign)
  {ex_K ex_VD ex_VP ex_CD ex_CP ex_HD ex_HP ex_D ex_Dtilde ex_HO ex_HJ ex_O ex_J : Type*}
  [Field ex_K] [AddCommGroup ex_VD] [Module ex_K ex_VD] [FiniteDimensional ex_K ex_VD]
  [AddCommGroup ex_VP] [Module ex_K ex_VP] [FiniteDimensional ex_K ex_VP]
  [Ring ex_CD] [Algebra ex_K ex_CD] [Ring ex_CP] [Algebra ex_K ex_CP]
  [Group ex_HD] [Group ex_HP] [Group ex_D] [Group ex_Dtilde]
    [Group ex_HO] [Group ex_HJ]
  (ex_f ex_c ex_x : ℕ)  [ExpChar ex_K p]
   (ex_hc : Odd ex_c) (ex_hCuspidal : (s + ex_c) % 2 = 0)
  (ex_ζ : ex_K) (ex_hζ : IsPrimitiveRoot ex_ζ 8) (ex_hq : Odd (p ^ ex_f))
  (ex_first : Fin (2 * s ^ 2))
  (ex_QD : QuadraticForm ex_K ex_VD) (ex_QP : QuadraticForm ex_K ex_VP)
  (ex_BD : Module.Basis (Fin (2 * s ^ 2 + ex_c) ⊕ Fin (2 * s ^ 2 + ex_c)) ex_K ex_VD)
  (ex_BP : Module.Basis (Fin (2 * s ^ 2 + ex_c) ⊕ Fin (2 * s ^ 2 + ex_c)) ex_K ex_VP)
  (ex_SOD : Subgroup (ex_VD ≃ₗ[ex_K] ex_VD)) (ex_SOP : Subgroup (ex_VP ≃ₗ[ex_K] ex_VP))
  (ex_cliffD : ex_HD →* ex_CD) (ex_cliffP : ex_HP →* ex_CP)
  (ex_hCliffD : Function.Injective ex_cliffD) (ex_hCliffP : Function.Injective ex_cliffP)
  (ex_ID : NaturalCoverInput (2 * s ^ 2 + ex_c) ex_QD ex_BD ex_SOD ex_cliffD)
  (ex_IP : NaturalCoverInput (2 * s ^ 2 + ex_c) ex_QP ex_BP ex_SOP ex_cliffP)
  (ex_B : Module.Basis (Index s ex_c) ex_K ex_VD)
  (ex_hQdiagonal : ∀ v, ex_QD v = ∑ i, (ex_B.repr v i) ^ 2)
  (ex_reflection : Index s ex_c → ex_VD ≃ₗ[ex_K] ex_VD)
  (ex_hReflection : ∀ i j, ex_reflection i (ex_B j) =
    ((-1 : ex_K) ^ (if i = j then 1 else 0)) • ex_B j)
  (ex_hEvenWord : ∀ word : List (Index s ex_c), ∀ u : ex_HD, Even word.length →
    ex_cliffD u = (word.map (fun i => ex_ID.iota (ex_B i))).prod →
    (ex_ID.natural u : ex_VD ≃ₗ[ex_K] ex_VD) = (word.map ex_reflection).prod)
  (ex_b ex_bPrime ex_T : ex_HD) (ex_R : Fin ex_c → ex_HD)
  (ex_hB : ex_cliffD ex_b = ex_ID.iota (ex_B (.inl (ex_first, false))) * ex_ID.iota (ex_B (.inl (ex_first, true))))
  (ex_hPrime : ex_cliffD ex_bPrime = ex_ID.iota (ex_B (.inl (ex_first, false))) ^ (ex_c % 2) *
    (List.ofFn (fun j => ex_ID.iota (ex_B (.inr (j, true))))).prod)
  (ex_hT : ex_cliffD ex_T = (List.ofFn (fun i => ex_ID.iota (ex_B (.inl (i, true))))).prod)
  (ex_hFactor : ∀ j, ex_cliffD (ex_R j) = algebraMap ex_K ex_CD ((ex_ζ + ex_ζ⁻¹)⁻¹) *
    (1 + ex_ID.iota (ex_B (.inr (j, false))) * ex_ID.iota (ex_B (.inr (j, true)))))
  (ex_sigmaScalar : ex_K →+* ex_K) (ex_hSigma : ∀ u, ex_sigmaScalar u = u ^ (p ^ ex_f))
  (ex_sigmaV : ex_VD →ₛₗ[ex_sigmaScalar] ex_VD) (ex_hSigmaB : ∀ i, ex_sigmaV (ex_B i) = ex_B i)
  (ex_FqNat ex_F0Nat ex_FNat : ex_SOD →* ex_SOD) (ex_FH : ex_HD →* ex_HD)
  (ex_hFqNat : ∀ t : ex_SOD, ∀ v : ex_VD,
    (ex_FqNat t : ex_VD ≃ₗ[ex_K] ex_VD) (ex_sigmaV v) = ex_sigmaV ((t : ex_VD ≃ₗ[ex_K] ex_VD) v))
  (ex_hSpinNatural : ∀ h, ex_ID.natural (ex_FH h) = ex_FNat (ex_ID.natural h))
  (ex_tNat : ex_SOD) (ex_hS : ex_ID.natural (ex_T * (List.ofFn ex_R).prod) = ex_tNat)
  (ex_hSPlus : ∀ i, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inl (i, false))) = ex_B (.inl (i, false)))
  (ex_hSMinus : ∀ i, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inl (i, true))) = -ex_B (.inl (i, true)))
  (ex_hSE : ∀ j, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inr (j, false))) = -ex_B (.inr (j, true)))
  (ex_hSJ : ∀ j, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inr (j, true))) = ex_B (.inr (j, false)))
  (ex_hF0 : ∀ z : ex_SOD, (ex_F0Nat z : ex_VD ≃ₗ[ex_K] ex_VD) =
    (ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ (s ^ 2 * (((p ^ ex_f - 1) / 2) % 2)) *
      (ex_FqNat z : ex_VD ≃ₗ[ex_K] ex_VD) *
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ (s ^ 2 * (((p ^ ex_f - 1) / 2) % 2)))⁻¹)
  (ex_hF : ∀ z : ex_SOD, (ex_FNat z : ex_VD ≃ₗ[ex_K] ex_VD) =
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ ex_x *
      ((ex_ID.natural ex_bPrime : ex_VD ≃ₗ[ex_K] ex_VD) * ex_B.equiv ex_B
        (Equiv.sumCongr (Equiv.prodCongrRight
          (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _)))) *
      (ex_F0Nat z : ex_VD ≃ₗ[ex_K] ex_VD) *
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ ex_x *
      ((ex_ID.natural ex_bPrime : ex_VD ≃ₗ[ex_K] ex_VD) * ex_B.equiv ex_B
        (Equiv.sumCongr (Equiv.prodCongrRight
          (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _))))⁻¹)
  (ex_piNat : ex_SOD →* ex_D) (ex_piSC : ex_HD →* ex_D)
  (ex_hNaturalDualSquare : ex_piNat.comp ex_ID.natural = ex_piSC)
  (ex_hKernelCentral : ∀ h, ex_piSC h = 1 → h ∈ Subgroup.center ex_HD)
  (ex_hPiMinus : ∀ z : ex_SOD, (∀ v : ex_VD, (z : ex_VD ≃ₗ[ex_K] ex_VD) v = -v) → ex_piNat z = 1)
  (ex_F : ex_D →* ex_D) (ex_hSpinDual : ∀ h, ex_piSC (ex_FH h) = ex_F (ex_piSC h))
  (ex_sDual : ex_D) (ex_hParameter : ex_piNat ex_tNat = ex_sDual)
  (ex_z0 ex_omega : Subgroup.center N) (ex_hz02 : ex_z0 ^ 2 = 1) (ex_hz0ne : ex_z0 ≠ 1)
  (ex_iN : N →* ex_HP) (ex_hInjectiveN : Function.Injective ex_iN)
  (ex_FPrimal : ex_HP →* ex_HP)
  (ex_hFixedPointsN : ∀ h, ex_FPrimal h = h ↔ ∃ n : N, ex_iN n = h)
  (ex_iNZ : Subgroup.center N →* Subgroup.center ex_HP)
  (ex_hCentreInclusion : ∀ z : Subgroup.center N, (ex_iNZ z : ex_HP) = ex_iN (z : N))
  (ex_E : Module.Basis (Fin (2 * (2 * s ^ 2 + ex_c))) ex_K ex_VP)
  (ex_hEUnit : ∀ i, ex_QP (ex_E i) = 1)
  (ex_hEOrthogonal : ∀ i j, i ≠ j → ex_QP (ex_E i + ex_E j) = 2)
  (ex_volumeCoeff : ex_Kˣ)
  (ex_hVolume : ex_cliffP (ex_iN (ex_omega : N)) = algebraMap ex_K ex_CP (ex_volumeCoeff : ex_K) *
    (List.ofFn (fun i => ex_IP.iota (ex_E i))).prod)
  (ex_FZ : Subgroup.center ex_HD →* Subgroup.center ex_HD)
  (ex_hCentralFrobenius : ∀ z : Subgroup.center ex_HD, (ex_FZ z : ex_HD) = ex_FH (z : ex_HD))
  (ex_rootFDual ex_rootFPrimal : doubledWeights (2 * s ^ 2 + ex_c) →+ doubledWeights (2 * s ^ 2 + ex_c))
  (ex_hRootFDual : ∀ a, ex_FZ (ex_ID.centreEval (Multiplicative.ofAdd a)) =
    ex_ID.centreEval (Multiplicative.ofAdd (ex_rootFDual a)))
  (ex_hRootFPrimal : ∀ a, ex_FPrimal (ex_IP.centreEval (Multiplicative.ofAdd a) : ex_HP) =
    (ex_IP.centreEval (Multiplicative.ofAdd (ex_rootFPrimal a)) : ex_HP))
  (ex_hRootFAdjoint : ∀ a d : doubledWeights (2 * s ^ 2 + ex_c),
    (∑ i, (ex_rootFDual a).val i * d.val i) =
    ∑ i, a.val i * (ex_rootFPrimal d).val i)
  (ex_finitePair : chargeQuotient ex_FZ →* (Subgroup.center N →* ℂˣ))
  (ex_pair : Subgroup.center ex_HD →* (Subgroup.center N →* ℂˣ))
  (ex_hDescent : ex_pair = ex_finitePair.comp (chargeMap ex_FZ))
  (ex_hCanonical : ∀ (a d : doubledWeights (2 * s ^ 2 + ex_c)) (z : Subgroup.center N),
    ex_iNZ z = ex_IP.centreEval (Multiplicative.ofAdd d) →
    (ex_finitePair (chargeMap ex_FZ (ex_ID.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((∑ i, a.val i * d.val i : ℤ) : ℂ) / 4)))
  (ex_hDuality : ∀ z : Subgroup.center ex_HD,
    (z : ex_HD) = ex_FH (ex_T * (List.ofFn ex_R).prod) * (ex_T * (List.ofFn ex_R).prod)⁻¹ →
    chi.realization.centralCharacter = ex_pair z)
  (ex_Ftilde : ex_Dtilde →* ex_Dtilde) (ex_q : ex_Dtilde →* ex_D)
  (ex_hqF : ∀ z, ex_q (ex_Ftilde z) = ex_F (ex_q z))
  (ex_sTilde : ex_Dtilde) (ex_hqs : ex_q ex_sTilde = ex_sDual) (ex_hFsTilde : ex_Ftilde ex_sTilde = ex_sTilde)
  (ex_Rfixed : Subgroup ex_Dtilde) (ex_hRfixed : ∀ z, z ∈ ex_Rfixed ↔ ex_Ftilde z = z)
  (ex_orthogonal : ex_O → Irr ex_HO) (ex_typeA : ex_J → Irr ex_HJ)
  (ex_hOrthogonal : Function.Injective ex_orthogonal) (ex_hTypeA : Function.Injective ex_typeA)
  (ex_cusp : ex_O) (ex_staircase : ex_J)
  (ex_hCuspRat : ∀ z, ∃ a : ℚ, ex_orthogonal ex_cusp z = (a : ℂ))
  (ex_hStaircaseRat : ∀ z, ∃ a : ℚ, ex_typeA ex_staircase z = (a : ℂ))
  (ex_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → ex_O → ex_O) (ex_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → ex_J → ex_J)
  (ex_hCoefficientO : ∀ tau label z, ex_orthogonal (ex_coefficientO tau label) z = tau (ex_orthogonal label z))
  (ex_hCoefficientJ : ∀ tau label z, ex_typeA (ex_coefficientJ tau label) z = tau (ex_typeA label z))
  (ex_lineEquiv : ↥(ex_q.ker ⊓ ex_Rfixed) ≃* (G ⧸ N →* ℂˣ))
  (ex_character : ex_Dtilde → ex_O × ex_J → Irr G)
  (ex_hG : BrauerRealisationInput G) (ex_hN : BrauerRealisationInput N)
  (ex_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ, ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (ex_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime r (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
    ∀ label, Irr.galoisConjugate ex_hG sigma0 (ex_character ex_sTilde label) =
      ex_character (ex_sTilde ^ r) (ex_coefficientO tau0 label.1, ex_coefficientJ tau0 label.2))
  (ex_hCentral : ∀ z : ↥(ex_q.ker ⊓ ex_Rfixed), ∀ label,
    ex_character (ex_sTilde * z) label =
      (ex_character ex_sTilde label).twist ((ex_lineEquiv z).comp (QuotientGroup.mk' N)))
   (ex_hrho : rho = ex_character ex_sTilde (ex_cusp, ex_staircase)),
  ∃ xi : Irr N, ∃ g : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (Uin.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
    ∃ eM : originalLower Uin thetaN ≃*
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN),
      (∀ m, (eM m).val = (MulAut.conjNormal g) m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation Uin thetaN).character m =
        (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character
          (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation Uin thetaN) =
        Module.finrank ℂ (space chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      Representation.IsIrreducible (betaRepresentation chi.realization.representation
        (Uin.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      ∃ beta : Irr (originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)),
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) < ⊤ ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).degree = 1 ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).field = cyclotomicField p ∧
        (∀ m, beta m = (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character m) ∧
        beta.degree = 2^(s-1) ∧
        characterInnerProduct (beta : originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) → ℂ)
          (fun m => chi m.val) = 1 ∧
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi) ∧
        chi.field ≤ beta.field ∧
        beta.field = chi.field ⊔ cyclotomicField p := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares caseSign hCase
  intro ex_K ex_VD ex_VP ex_CD ex_CP ex_HD ex_HP ex_D
  intro ex_Dtilde ex_HO ex_HJ ex_O ex_J _ _ _
  intro _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ ex_f ex_c
  intro ex_x _ ex_hc ex_hCuspidal ex_ζ ex_hζ ex_hq ex_first
  intro ex_QD ex_QP ex_BD ex_BP ex_SOD ex_SOP ex_cliffD ex_cliffP
  intro ex_hCliffD ex_hCliffP ex_ID ex_IP ex_B ex_hQdiagonal ex_reflection ex_hReflection
  intro ex_hEvenWord ex_b ex_bPrime ex_T ex_R ex_hB ex_hPrime ex_hT
  intro ex_hFactor ex_sigmaScalar ex_hSigma ex_sigmaV ex_hSigmaB ex_FqNat ex_F0Nat ex_FNat
  intro ex_FH ex_hFqNat ex_hSpinNatural ex_tNat ex_hS ex_hSPlus ex_hSMinus ex_hSE
  intro ex_hSJ ex_hF0 ex_hF ex_piNat ex_piSC ex_hNaturalDualSquare ex_hKernelCentral ex_hPiMinus
  intro ex_F ex_hSpinDual ex_sDual ex_hParameter ex_z0 ex_omega ex_hz02 ex_hz0ne
  intro ex_iN ex_hInjectiveN ex_FPrimal ex_hFixedPointsN ex_iNZ ex_hCentreInclusion ex_E ex_hEUnit
  intro ex_hEOrthogonal ex_volumeCoeff ex_hVolume ex_FZ ex_hCentralFrobenius ex_rootFDual ex_rootFPrimal ex_hRootFDual
  intro ex_hRootFPrimal ex_hRootFAdjoint ex_finitePair ex_pair ex_hDescent ex_hCanonical ex_hDuality ex_Ftilde
  intro ex_q ex_hqF ex_sTilde ex_hqs ex_hFsTilde ex_Rfixed ex_hRfixed ex_orthogonal
  intro ex_typeA ex_hOrthogonal ex_hTypeA ex_cusp ex_staircase ex_hCuspRat ex_hStaircaseRat ex_coefficientO
  intro ex_coefficientJ ex_hCoefficientO ex_hCoefficientJ ex_lineEquiv ex_character ex_hG ex_hN ex_hcomplex
  intro ex_hSV ex_hCentral ex_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate⟩ :=
    OddDOriginalY1SelectedACSeparationR67.same_selected_case_A_separation
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
      j FH FT FZ hFZ hjF model hN Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
      Xmatrix hcentral hformula zH minusOne volumeH cliff generator FA delta hVolume hSigned
      hzH hz hnegative hcentre hpsi n hn hChainDimension hBlockMultiplicity hX blockEnum hSquares caseSign hCase
  have hpacketKappa : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure)) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate ex_hN sigma chi) rho := by
    intro sigma hkappa
    obtain ⟨hcharge, exponent, hoddExponent, hcop, hmod, hpower,
        nu, hnu, htwist, hpacket, hgiven⟩ :=
      OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet
        (K := ex_K) (VD := ex_VD) (VP := ex_VP) (CD := ex_CD)
        (CP := ex_CP) (HD := ex_HD) (HP := ex_HP) (D := ex_D)
        (Dtilde := ex_Dtilde) (G := G) (HO := ex_HO) (HJ := ex_HJ)
        (O := ex_O) (J := ex_J) (p := p) (f := ex_f)
        (s := s) (c := ex_c) (x := ex_x) (hs := hs)
        (hc := ex_hc) (hCuspidal := ex_hCuspidal) (ζ := ex_ζ) (hζ := ex_hζ)
        (hq := ex_hq) (first := ex_first) (QD := ex_QD) (QP := ex_QP)
        (BD := ex_BD) (BP := ex_BP) (SOD := ex_SOD) (SOP := ex_SOP)
        (cliffD := ex_cliffD) (cliffP := ex_cliffP) (hCliffD := ex_hCliffD) (hCliffP := ex_hCliffP)
        (ID := ex_ID) (IP := ex_IP) (B := ex_B) (hQdiagonal := ex_hQdiagonal)
        (reflection := ex_reflection) (hReflection := ex_hReflection) (hEvenWord := ex_hEvenWord) (b := ex_b)
        (bPrime := ex_bPrime) (T := ex_T) (R := ex_R) (hB := ex_hB)
        (hPrime := ex_hPrime) (hT := ex_hT) (hFactor := ex_hFactor) (sigmaScalar := ex_sigmaScalar)
        (hSigma := ex_hSigma) (sigmaV := ex_sigmaV) (hSigmaB := ex_hSigmaB) (FqNat := ex_FqNat)
        (F0Nat := ex_F0Nat) (FNat := ex_FNat) (FH := ex_FH) (hFqNat := ex_hFqNat)
        (hSpinNatural := ex_hSpinNatural) (tNat := ex_tNat) (hS := ex_hS) (hSPlus := ex_hSPlus)
        (hSMinus := ex_hSMinus) (hSE := ex_hSE) (hSJ := ex_hSJ) (hF0 := ex_hF0)
        (hF := ex_hF) (piNat := ex_piNat) (piSC := ex_piSC) (hNaturalDualSquare := ex_hNaturalDualSquare)
        (hKernelCentral := ex_hKernelCentral) (hPiMinus := ex_hPiMinus) (F := ex_F) (hSpinDual := ex_hSpinDual)
        (sDual := ex_sDual) (hParameter := ex_hParameter) (N := N) (chi := chi)
        (z0 := ex_z0) (omega := ex_omega) (hz02 := ex_hz02) (hz0ne := ex_hz0ne)
        (iN := ex_iN) (hInjectiveN := ex_hInjectiveN) (FPrimal := ex_FPrimal) (hFixedPointsN := ex_hFixedPointsN)
        (iNZ := ex_iNZ) (hCentreInclusion := ex_hCentreInclusion) (E := ex_E) (hEUnit := ex_hEUnit)
        (hEOrthogonal := ex_hEOrthogonal) (volumeCoeff := ex_volumeCoeff) (hVolume := ex_hVolume) (FZ := ex_FZ)
        (hCentralFrobenius := ex_hCentralFrobenius) (rootFDual := ex_rootFDual) (rootFPrimal := ex_rootFPrimal) (hRootFDual := ex_hRootFDual)
        (hRootFPrimal := ex_hRootFPrimal) (hRootFAdjoint := ex_hRootFAdjoint) (finitePair := ex_finitePair) (pair := ex_pair)
        (hDescent := ex_hDescent) (hCanonical := ex_hCanonical) (hDuality := ex_hDuality) (Ftilde := ex_Ftilde)
        (q := ex_q) (hqF := ex_hqF) (sTilde := ex_sTilde) (hqs := ex_hqs)
        (hFsTilde := ex_hFsTilde) (Rfixed := ex_Rfixed) (hRfixed := ex_hRfixed) (orthogonal := ex_orthogonal)
        (typeA := ex_typeA) (hOrthogonal := ex_hOrthogonal) (hTypeA := ex_hTypeA) (cusp := ex_cusp)
        (staircase := ex_staircase) (hCuspRat := ex_hCuspRat) (hStaircaseRat := ex_hStaircaseRat) (coefficientO := ex_coefficientO)
        (coefficientJ := ex_coefficientJ) (hCoefficientO := ex_hCoefficientO) (hCoefficientJ := ex_hCoefficientJ) (lineEquiv := ex_lineEquiv)
        (character := ex_character) (hG := ex_hG) (hN := ex_hN) (hcomplex := ex_hcomplex)
        (hSV := ex_hSV) (hCentral := ex_hCentral) (rho := rho) (hrho := ex_hrho)
        (hchi := hchi)
        sigma hkappa
    exact hgiven
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hfields := cachedExactField chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    ex_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (cachedBetaProjectorValue chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hmult hlower hupper hseparate hpacketKappa
  exact ⟨himage, hvalues, hseparate, hfields.1, hfields.2⟩


include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case C exact field for GIVEN chi and retained beta. -/
theorem same_selected_case_C_exceptional_exact_field (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : Subgroup N := (U selected.val).subgroupOf N;
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val);
  ∀ {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (U selected.val) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ)
  (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    (thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (U selected.val) N) Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  {A : Type} [Group A]
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  [hPerfect : Group.IsPerfect N] [hSimple : IsSimpleGroup (N ⧸ Subgroup.center N)]
  (hcentre : OriginalFiniteCentreInput p FH) (hpsi : psi ≠ 1)
  (n : ℕ) (hn : 5 ≤ n) (hChainDimension : ∑ v, lengths v = 2*n)
  (hBlockMultiplicity : ∀ d, (Finset.univ.filter (fun v => lengths v = d)).card ≤ 2)
  (hX : Xmatrix = shiftOperator lengths Fq)
  (blockEnum : Fin (2*s) ≃ S)
  (hSquares : ∀ i, generator i ^ 2 = (minusOne : A) ^ ((lengths (blockEnum i) - 1) / 2))
  (hCase : (∑ k, delta k) = 1)
  {ex_K ex_VD ex_VP ex_CD ex_CP ex_HD ex_HP ex_D ex_Dtilde ex_HO ex_HJ ex_O ex_J : Type*}
  [Field ex_K] [AddCommGroup ex_VD] [Module ex_K ex_VD] [FiniteDimensional ex_K ex_VD]
  [AddCommGroup ex_VP] [Module ex_K ex_VP] [FiniteDimensional ex_K ex_VP]
  [Ring ex_CD] [Algebra ex_K ex_CD] [Ring ex_CP] [Algebra ex_K ex_CP]
  [Group ex_HD] [Group ex_HP] [Group ex_D] [Group ex_Dtilde]
    [Group ex_HO] [Group ex_HJ]
  (ex_f ex_c ex_x : ℕ)  [ExpChar ex_K p]
   (ex_hc : Odd ex_c) (ex_hCuspidal : (s + ex_c) % 2 = 0)
  (ex_ζ : ex_K) (ex_hζ : IsPrimitiveRoot ex_ζ 8) (ex_hq : Odd (p ^ ex_f))
  (ex_first : Fin (2 * s ^ 2))
  (ex_QD : QuadraticForm ex_K ex_VD) (ex_QP : QuadraticForm ex_K ex_VP)
  (ex_BD : Module.Basis (Fin (2 * s ^ 2 + ex_c) ⊕ Fin (2 * s ^ 2 + ex_c)) ex_K ex_VD)
  (ex_BP : Module.Basis (Fin (2 * s ^ 2 + ex_c) ⊕ Fin (2 * s ^ 2 + ex_c)) ex_K ex_VP)
  (ex_SOD : Subgroup (ex_VD ≃ₗ[ex_K] ex_VD)) (ex_SOP : Subgroup (ex_VP ≃ₗ[ex_K] ex_VP))
  (ex_cliffD : ex_HD →* ex_CD) (ex_cliffP : ex_HP →* ex_CP)
  (ex_hCliffD : Function.Injective ex_cliffD) (ex_hCliffP : Function.Injective ex_cliffP)
  (ex_ID : NaturalCoverInput (2 * s ^ 2 + ex_c) ex_QD ex_BD ex_SOD ex_cliffD)
  (ex_IP : NaturalCoverInput (2 * s ^ 2 + ex_c) ex_QP ex_BP ex_SOP ex_cliffP)
  (ex_B : Module.Basis (Index s ex_c) ex_K ex_VD)
  (ex_hQdiagonal : ∀ v, ex_QD v = ∑ i, (ex_B.repr v i) ^ 2)
  (ex_reflection : Index s ex_c → ex_VD ≃ₗ[ex_K] ex_VD)
  (ex_hReflection : ∀ i j, ex_reflection i (ex_B j) =
    ((-1 : ex_K) ^ (if i = j then 1 else 0)) • ex_B j)
  (ex_hEvenWord : ∀ word : List (Index s ex_c), ∀ u : ex_HD, Even word.length →
    ex_cliffD u = (word.map (fun i => ex_ID.iota (ex_B i))).prod →
    (ex_ID.natural u : ex_VD ≃ₗ[ex_K] ex_VD) = (word.map ex_reflection).prod)
  (ex_b ex_bPrime ex_T : ex_HD) (ex_R : Fin ex_c → ex_HD)
  (ex_hB : ex_cliffD ex_b = ex_ID.iota (ex_B (.inl (ex_first, false))) * ex_ID.iota (ex_B (.inl (ex_first, true))))
  (ex_hPrime : ex_cliffD ex_bPrime = ex_ID.iota (ex_B (.inl (ex_first, false))) ^ (ex_c % 2) *
    (List.ofFn (fun j => ex_ID.iota (ex_B (.inr (j, true))))).prod)
  (ex_hT : ex_cliffD ex_T = (List.ofFn (fun i => ex_ID.iota (ex_B (.inl (i, true))))).prod)
  (ex_hFactor : ∀ j, ex_cliffD (ex_R j) = algebraMap ex_K ex_CD ((ex_ζ + ex_ζ⁻¹)⁻¹) *
    (1 + ex_ID.iota (ex_B (.inr (j, false))) * ex_ID.iota (ex_B (.inr (j, true)))))
  (ex_sigmaScalar : ex_K →+* ex_K) (ex_hSigma : ∀ u, ex_sigmaScalar u = u ^ (p ^ ex_f))
  (ex_sigmaV : ex_VD →ₛₗ[ex_sigmaScalar] ex_VD) (ex_hSigmaB : ∀ i, ex_sigmaV (ex_B i) = ex_B i)
  (ex_FqNat ex_F0Nat ex_FNat : ex_SOD →* ex_SOD) (ex_FH : ex_HD →* ex_HD)
  (ex_hFqNat : ∀ t : ex_SOD, ∀ v : ex_VD,
    (ex_FqNat t : ex_VD ≃ₗ[ex_K] ex_VD) (ex_sigmaV v) = ex_sigmaV ((t : ex_VD ≃ₗ[ex_K] ex_VD) v))
  (ex_hSpinNatural : ∀ h, ex_ID.natural (ex_FH h) = ex_FNat (ex_ID.natural h))
  (ex_tNat : ex_SOD) (ex_hS : ex_ID.natural (ex_T * (List.ofFn ex_R).prod) = ex_tNat)
  (ex_hSPlus : ∀ i, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inl (i, false))) = ex_B (.inl (i, false)))
  (ex_hSMinus : ∀ i, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inl (i, true))) = -ex_B (.inl (i, true)))
  (ex_hSE : ∀ j, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inr (j, false))) = -ex_B (.inr (j, true)))
  (ex_hSJ : ∀ j, (ex_tNat : ex_VD ≃ₗ[ex_K] ex_VD) (ex_B (.inr (j, true))) = ex_B (.inr (j, false)))
  (ex_hF0 : ∀ z : ex_SOD, (ex_F0Nat z : ex_VD ≃ₗ[ex_K] ex_VD) =
    (ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ (s ^ 2 * (((p ^ ex_f - 1) / 2) % 2)) *
      (ex_FqNat z : ex_VD ≃ₗ[ex_K] ex_VD) *
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ (s ^ 2 * (((p ^ ex_f - 1) / 2) % 2)))⁻¹)
  (ex_hF : ∀ z : ex_SOD, (ex_FNat z : ex_VD ≃ₗ[ex_K] ex_VD) =
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ ex_x *
      ((ex_ID.natural ex_bPrime : ex_VD ≃ₗ[ex_K] ex_VD) * ex_B.equiv ex_B
        (Equiv.sumCongr (Equiv.prodCongrRight
          (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _)))) *
      (ex_F0Nat z : ex_VD ≃ₗ[ex_K] ex_VD) *
    ((ex_ID.natural ex_b : ex_VD ≃ₗ[ex_K] ex_VD) ^ ex_x *
      ((ex_ID.natural ex_bPrime : ex_VD ≃ₗ[ex_K] ex_VD) * ex_B.equiv ex_B
        (Equiv.sumCongr (Equiv.prodCongrRight
          (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true)) (Equiv.refl _))))⁻¹)
  (ex_piNat : ex_SOD →* ex_D) (ex_piSC : ex_HD →* ex_D)
  (ex_hNaturalDualSquare : ex_piNat.comp ex_ID.natural = ex_piSC)
  (ex_hKernelCentral : ∀ h, ex_piSC h = 1 → h ∈ Subgroup.center ex_HD)
  (ex_hPiMinus : ∀ z : ex_SOD, (∀ v : ex_VD, (z : ex_VD ≃ₗ[ex_K] ex_VD) v = -v) → ex_piNat z = 1)
  (ex_F : ex_D →* ex_D) (ex_hSpinDual : ∀ h, ex_piSC (ex_FH h) = ex_F (ex_piSC h))
  (ex_sDual : ex_D) (ex_hParameter : ex_piNat ex_tNat = ex_sDual)
  (ex_z0 ex_omega : Subgroup.center N) (ex_hz02 : ex_z0 ^ 2 = 1) (ex_hz0ne : ex_z0 ≠ 1)
  (ex_iN : N →* ex_HP) (ex_hInjectiveN : Function.Injective ex_iN)
  (ex_FPrimal : ex_HP →* ex_HP)
  (ex_hFixedPointsN : ∀ h, ex_FPrimal h = h ↔ ∃ n : N, ex_iN n = h)
  (ex_iNZ : Subgroup.center N →* Subgroup.center ex_HP)
  (ex_hCentreInclusion : ∀ z : Subgroup.center N, (ex_iNZ z : ex_HP) = ex_iN (z : N))
  (ex_E : Module.Basis (Fin (2 * (2 * s ^ 2 + ex_c))) ex_K ex_VP)
  (ex_hEUnit : ∀ i, ex_QP (ex_E i) = 1)
  (ex_hEOrthogonal : ∀ i j, i ≠ j → ex_QP (ex_E i + ex_E j) = 2)
  (ex_volumeCoeff : ex_Kˣ)
  (ex_hVolume : ex_cliffP (ex_iN (ex_omega : N)) = algebraMap ex_K ex_CP (ex_volumeCoeff : ex_K) *
    (List.ofFn (fun i => ex_IP.iota (ex_E i))).prod)
  (ex_FZ : Subgroup.center ex_HD →* Subgroup.center ex_HD)
  (ex_hCentralFrobenius : ∀ z : Subgroup.center ex_HD, (ex_FZ z : ex_HD) = ex_FH (z : ex_HD))
  (ex_rootFDual ex_rootFPrimal : doubledWeights (2 * s ^ 2 + ex_c) →+ doubledWeights (2 * s ^ 2 + ex_c))
  (ex_hRootFDual : ∀ a, ex_FZ (ex_ID.centreEval (Multiplicative.ofAdd a)) =
    ex_ID.centreEval (Multiplicative.ofAdd (ex_rootFDual a)))
  (ex_hRootFPrimal : ∀ a, ex_FPrimal (ex_IP.centreEval (Multiplicative.ofAdd a) : ex_HP) =
    (ex_IP.centreEval (Multiplicative.ofAdd (ex_rootFPrimal a)) : ex_HP))
  (ex_hRootFAdjoint : ∀ a d : doubledWeights (2 * s ^ 2 + ex_c),
    (∑ i, (ex_rootFDual a).val i * d.val i) =
    ∑ i, a.val i * (ex_rootFPrimal d).val i)
  (ex_finitePair : chargeQuotient ex_FZ →* (Subgroup.center N →* ℂˣ))
  (ex_pair : Subgroup.center ex_HD →* (Subgroup.center N →* ℂˣ))
  (ex_hDescent : ex_pair = ex_finitePair.comp (chargeMap ex_FZ))
  (ex_hCanonical : ∀ (a d : doubledWeights (2 * s ^ 2 + ex_c)) (z : Subgroup.center N),
    ex_iNZ z = ex_IP.centreEval (Multiplicative.ofAdd d) →
    (ex_finitePair (chargeMap ex_FZ (ex_ID.centreEval (Multiplicative.ofAdd a))) z : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((∑ i, a.val i * d.val i : ℤ) : ℂ) / 4)))
  (ex_hDuality : ∀ z : Subgroup.center ex_HD,
    (z : ex_HD) = ex_FH (ex_T * (List.ofFn ex_R).prod) * (ex_T * (List.ofFn ex_R).prod)⁻¹ →
    chi.realization.centralCharacter = ex_pair z)
  (ex_Ftilde : ex_Dtilde →* ex_Dtilde) (ex_q : ex_Dtilde →* ex_D)
  (ex_hqF : ∀ z, ex_q (ex_Ftilde z) = ex_F (ex_q z))
  (ex_sTilde : ex_Dtilde) (ex_hqs : ex_q ex_sTilde = ex_sDual) (ex_hFsTilde : ex_Ftilde ex_sTilde = ex_sTilde)
  (ex_Rfixed : Subgroup ex_Dtilde) (ex_hRfixed : ∀ z, z ∈ ex_Rfixed ↔ ex_Ftilde z = z)
  (ex_orthogonal : ex_O → Irr ex_HO) (ex_typeA : ex_J → Irr ex_HJ)
  (ex_hOrthogonal : Function.Injective ex_orthogonal) (ex_hTypeA : Function.Injective ex_typeA)
  (ex_cusp : ex_O) (ex_staircase : ex_J)
  (ex_hCuspRat : ∀ z, ∃ a : ℚ, ex_orthogonal ex_cusp z = (a : ℂ))
  (ex_hStaircaseRat : ∀ z, ∃ a : ℚ, ex_typeA ex_staircase z = (a : ℂ))
  (ex_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → ex_O → ex_O) (ex_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → ex_J → ex_J)
  (ex_hCoefficientO : ∀ tau label z, ex_orthogonal (ex_coefficientO tau label) z = tau (ex_orthogonal label z))
  (ex_hCoefficientJ : ∀ tau label z, ex_typeA (ex_coefficientJ tau label) z = tau (ex_typeA label z))
  (ex_lineEquiv : ↥(ex_q.ker ⊓ ex_Rfixed) ≃* (G ⧸ N →* ℂˣ))
  (ex_character : ex_Dtilde → ex_O × ex_J → Irr G)
  (ex_hG : BrauerRealisationInput G) (ex_hN : BrauerRealisationInput N)
  (ex_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ, ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (ex_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime r (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
    ∀ label, Irr.galoisConjugate ex_hG sigma0 (ex_character ex_sTilde label) =
      ex_character (ex_sTilde ^ r) (ex_coefficientO tau0 label.1, ex_coefficientJ tau0 label.2))
  (ex_hCentral : ∀ z : ↥(ex_q.ker ⊓ ex_Rfixed), ∀ label,
    ex_character (ex_sTilde * z) label =
      (ex_character ex_sTilde label).twist ((ex_lineEquiv z).comp (QuotientGroup.mk' N)))
   (ex_hrho : rho = ex_character ex_sTilde (ex_cusp, ex_staircase)),
  ∃ xi : Irr N, ∃ g : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (Uin.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
    ∃ eM : originalLower Uin thetaN ≃*
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN),
      (∀ m, (eM m).val = (MulAut.conjNormal g) m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation Uin thetaN).character m =
        (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character
          (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation Uin thetaN) =
        Module.finrank ℂ (space chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      Representation.IsIrreducible (betaRepresentation chi.realization.representation
        (Uin.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) ∧
      ∃ beta : Irr (originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)),
        originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) < ⊤ ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).degree = 1 ∧
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN).field = cyclotomicField p ∧
        (∀ m, beta m = (betaRepresentation chi.realization.representation
          (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)).character m) ∧
        beta.degree = 2^(s-1) ∧
        characterInnerProduct (beta : originalLower (Uin.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN) → ℂ)
          (fun m => chi m.val) = 1 ∧
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi) ∧
        chi.field ≤ beta.field ∧
        beta.field = chi.field ⊔ cyclotomicField p := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares hCase
  intro ex_K ex_VD ex_VP ex_CD ex_CP ex_HD ex_HP ex_D
  intro ex_Dtilde ex_HO ex_HJ ex_O ex_J _ _ _
  intro _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ ex_f ex_c
  intro ex_x _ ex_hc ex_hCuspidal ex_ζ ex_hζ ex_hq ex_first
  intro ex_QD ex_QP ex_BD ex_BP ex_SOD ex_SOP ex_cliffD ex_cliffP
  intro ex_hCliffD ex_hCliffP ex_ID ex_IP ex_B ex_hQdiagonal ex_reflection ex_hReflection
  intro ex_hEvenWord ex_b ex_bPrime ex_T ex_R ex_hB ex_hPrime ex_hT
  intro ex_hFactor ex_sigmaScalar ex_hSigma ex_sigmaV ex_hSigmaB ex_FqNat ex_F0Nat ex_FNat
  intro ex_FH ex_hFqNat ex_hSpinNatural ex_tNat ex_hS ex_hSPlus ex_hSMinus ex_hSE
  intro ex_hSJ ex_hF0 ex_hF ex_piNat ex_piSC ex_hNaturalDualSquare ex_hKernelCentral ex_hPiMinus
  intro ex_F ex_hSpinDual ex_sDual ex_hParameter ex_z0 ex_omega ex_hz02 ex_hz0ne
  intro ex_iN ex_hInjectiveN ex_FPrimal ex_hFixedPointsN ex_iNZ ex_hCentreInclusion ex_E ex_hEUnit
  intro ex_hEOrthogonal ex_volumeCoeff ex_hVolume ex_FZ ex_hCentralFrobenius ex_rootFDual ex_rootFPrimal ex_hRootFDual
  intro ex_hRootFPrimal ex_hRootFAdjoint ex_finitePair ex_pair ex_hDescent ex_hCanonical ex_hDuality ex_Ftilde
  intro ex_q ex_hqF ex_sTilde ex_hqs ex_hFsTilde ex_Rfixed ex_hRfixed ex_orthogonal
  intro ex_typeA ex_hOrthogonal ex_hTypeA ex_cusp ex_staircase ex_hCuspRat ex_hStaircaseRat ex_coefficientO
  intro ex_coefficientJ ex_hCoefficientO ex_hCoefficientJ ex_lineEquiv ex_character ex_hG ex_hN ex_hcomplex
  intro ex_hSV ex_hCentral ex_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate⟩ :=
    OddDOriginalY1SelectedACSeparationR67.same_selected_case_C_separation
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
      j FH FT FZ hFZ hjF model hN Ubar hU Pbar EH hEP
      lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
      Xmatrix hcentral hformula zH minusOne volumeH cliff generator FA delta hVolume hSigned
      hzH hz hnegative hcentre hpsi n hn hChainDimension hBlockMultiplicity hX blockEnum hSquares hCase
  have hpacketKappa : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure)) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate ex_hN sigma chi) rho := by
    intro sigma hkappa
    obtain ⟨hcharge, exponent, hoddExponent, hcop, hmod, hpower,
        nu, hnu, htwist, hpacket, hgiven⟩ :=
      OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet
        (K := ex_K) (VD := ex_VD) (VP := ex_VP) (CD := ex_CD)
        (CP := ex_CP) (HD := ex_HD) (HP := ex_HP) (D := ex_D)
        (Dtilde := ex_Dtilde) (G := G) (HO := ex_HO) (HJ := ex_HJ)
        (O := ex_O) (J := ex_J) (p := p) (f := ex_f)
        (s := s) (c := ex_c) (x := ex_x) (hs := hs)
        (hc := ex_hc) (hCuspidal := ex_hCuspidal) (ζ := ex_ζ) (hζ := ex_hζ)
        (hq := ex_hq) (first := ex_first) (QD := ex_QD) (QP := ex_QP)
        (BD := ex_BD) (BP := ex_BP) (SOD := ex_SOD) (SOP := ex_SOP)
        (cliffD := ex_cliffD) (cliffP := ex_cliffP) (hCliffD := ex_hCliffD) (hCliffP := ex_hCliffP)
        (ID := ex_ID) (IP := ex_IP) (B := ex_B) (hQdiagonal := ex_hQdiagonal)
        (reflection := ex_reflection) (hReflection := ex_hReflection) (hEvenWord := ex_hEvenWord) (b := ex_b)
        (bPrime := ex_bPrime) (T := ex_T) (R := ex_R) (hB := ex_hB)
        (hPrime := ex_hPrime) (hT := ex_hT) (hFactor := ex_hFactor) (sigmaScalar := ex_sigmaScalar)
        (hSigma := ex_hSigma) (sigmaV := ex_sigmaV) (hSigmaB := ex_hSigmaB) (FqNat := ex_FqNat)
        (F0Nat := ex_F0Nat) (FNat := ex_FNat) (FH := ex_FH) (hFqNat := ex_hFqNat)
        (hSpinNatural := ex_hSpinNatural) (tNat := ex_tNat) (hS := ex_hS) (hSPlus := ex_hSPlus)
        (hSMinus := ex_hSMinus) (hSE := ex_hSE) (hSJ := ex_hSJ) (hF0 := ex_hF0)
        (hF := ex_hF) (piNat := ex_piNat) (piSC := ex_piSC) (hNaturalDualSquare := ex_hNaturalDualSquare)
        (hKernelCentral := ex_hKernelCentral) (hPiMinus := ex_hPiMinus) (F := ex_F) (hSpinDual := ex_hSpinDual)
        (sDual := ex_sDual) (hParameter := ex_hParameter) (N := N) (chi := chi)
        (z0 := ex_z0) (omega := ex_omega) (hz02 := ex_hz02) (hz0ne := ex_hz0ne)
        (iN := ex_iN) (hInjectiveN := ex_hInjectiveN) (FPrimal := ex_FPrimal) (hFixedPointsN := ex_hFixedPointsN)
        (iNZ := ex_iNZ) (hCentreInclusion := ex_hCentreInclusion) (E := ex_E) (hEUnit := ex_hEUnit)
        (hEOrthogonal := ex_hEOrthogonal) (volumeCoeff := ex_volumeCoeff) (hVolume := ex_hVolume) (FZ := ex_FZ)
        (hCentralFrobenius := ex_hCentralFrobenius) (rootFDual := ex_rootFDual) (rootFPrimal := ex_rootFPrimal) (hRootFDual := ex_hRootFDual)
        (hRootFPrimal := ex_hRootFPrimal) (hRootFAdjoint := ex_hRootFAdjoint) (finitePair := ex_finitePair) (pair := ex_pair)
        (hDescent := ex_hDescent) (hCanonical := ex_hCanonical) (hDuality := ex_hDuality) (Ftilde := ex_Ftilde)
        (q := ex_q) (hqF := ex_hqF) (sTilde := ex_sTilde) (hqs := ex_hqs)
        (hFsTilde := ex_hFsTilde) (Rfixed := ex_Rfixed) (hRfixed := ex_hRfixed) (orthogonal := ex_orthogonal)
        (typeA := ex_typeA) (hOrthogonal := ex_hOrthogonal) (hTypeA := ex_hTypeA) (cusp := ex_cusp)
        (staircase := ex_staircase) (hCuspRat := ex_hCuspRat) (hStaircaseRat := ex_hStaircaseRat) (coefficientO := ex_coefficientO)
        (coefficientJ := ex_coefficientJ) (hCoefficientO := ex_hCoefficientO) (hCoefficientJ := ex_hCoefficientJ) (lineEquiv := ex_lineEquiv)
        (character := ex_character) (hG := ex_hG) (hN := ex_hN) (hcomplex := ex_hcomplex)
        (hSV := ex_hSV) (hCentral := ex_hCentral) (rho := rho) (hrho := ex_hrho)
        (hchi := hchi)
        sigma hkappa
    exact hgiven
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hfields := cachedExactField chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    ex_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (cachedBetaProjectorValue chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hmult hlower hupper hseparate hpacketKappa
  exact ⟨himage, hvalues, hseparate, hfields.1, hfields.2⟩

end Feit.OddDOriginalY1ExceptionalSelectedACFieldR67
