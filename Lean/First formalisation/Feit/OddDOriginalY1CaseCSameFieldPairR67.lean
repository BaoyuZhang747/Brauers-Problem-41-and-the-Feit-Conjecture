import Feit.OddDOriginalY1CaseCLiteralPairOrbitsR67
import Feit.OddDOriginalY1SelectedACExactFieldR67

/-! Original Case C canonical-pair uniqueness at the SAME exact-field pair.
The literal original input dictionaries are deduplicated on their common
Taylor/model objects. Each accepted parent is called once. No equality of
independently selected conjugators or characters is assumed. The full exact
field result, actual beta and lower equivalence are retained; canonical
Taylor-family N-conjugacy is proved at that field witness. Full Aut(N) closure
and the final matched selector remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1CaseCSameFieldPairR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2 OddDOriginalProjectorSeparationR54
open OddDOriginalY1NaturalInverterR67

open OddDOriginalY0GivenPairLineR66 OrdinarySelectedPairInertiaR6
open OddDOriginalCaseCCoinvariantsR67 OddDOriginalCaseCDiagonalBoundaryR67

local instance {H : Type} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) : Group (CentreCoinvariants FZ) :=
  inferInstanceAs (Group (Subgroup.center H ⧸ (centreDifference FZ).range))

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
theorem original_same_selected_case_C_field_pair (hs : 2 ≤ s)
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
  [hAbelian : IsMulCommutative (G ⧸ N)]
  {OComp RComp AComp : Type} [Group OComp] [Group RComp] [Group AComp]
  (iComp : RComp →* OComp) (hiComp : Function.Injective iComp) (piComp : RComp →* AComp)
  (rComp mComp eComp : OComp) (oddComp : Bool) (kComp gComp : RComp)
  (hikComp : iComp kComp=rComp*mComp)
  (higComp : iComp gComp=(if oddComp then eComp*rComp else eComp))
  (hrComp : rComp*rComp=1) (hmComp : mComp*mComp=1) (heComp : eComp*eComp=1)
  (hrmComp : Commute rComp mComp) (hswapComp : eComp*rComp*eComp⁻¹=mComp)
  (FbaseComp : OComp →* OComp)
  (hFrComp : FbaseComp rComp=rComp) (hFmComp : FbaseComp mComp=mComp)
  (hFeComp : FbaseComp eComp=eComp)
  (FRComp : RComp →* RComp) (FAComp : AComp →* AComp) (xComp : Bool)
  (hFRComp : ∀ a : RComp, iComp (FRComp a)=
    MulAut.conj (OddDOriginalComponentTwistsR55.componentWord
      (iComp kComp) (iComp gComp) (xComp,true)*rComp) (FbaseComp (iComp a)))
  (hFAComp : ∀ a : RComp, FAComp (piComp a)=piComp (FRComp a))
  (hcoordinates : Function.Bijective
    (OddDOriginalComponentTwistsR55.componentWord (piComp kComp) (piComp gComp)))
  {OL JL : Type} [MulAction (FAComp.eqLocus (MonoidHom.id AComp)) (OL×JL)]
  (rows : OL → Finset ℕ × Finset ℕ) (graphComp : OL → OL)
  (cusp : OL) (staircase : JL)
  (hrows : rows cusp=(Finset.range (2*s),∅))
  (hgraph : ∀ label, (rows label).1≠(rows label).2 → graphComp label=label)
  (hkComp : ∀ a : FAComp.eqLocus (MonoidHom.id AComp), (a : AComp)=piComp kComp →
    ∀ u : OL, ∀ t : JL, a•(u,t)=(graphComp u,t))
  {ZD Ddual : Type} [Group ZD] [Group Ddual]
  (iota : ZD →* Ddual) (Fdual : MulAut Ddual) (sDual : Ddual)
  (lineEquiv : ZD ≃* (G ⧸ N →* ℂˣ))
  (scalar : FAComp.eqLocus (MonoidHom.id AComp) →* ZD)
  (representative : FAComp.eqLocus (MonoidHom.id AComp) → Ddual)
  (character : Ddual → (OL×JL) → Irr G)
  (hiota : ∀ z d, Commute (iota z) d)
  (hfixedComp : ∀ a, Fdual (representative a)=representative a)
  (hcommComp : ∀ a,
    (representative a)⁻¹*sDual⁻¹*representative a*sDual=iota (scalar a))
  (hconjugation : ∀ a, Fdual (representative a)=representative a → ∀ label,
    character (representative a*sDual*(representative a)⁻¹) (a•label)=
      character sDual label)
  (hcentralComp : ∀ z label g,
    character (iota z*sDual) label g=
      (lineEquiv z (QuotientGroup.mk' N g) : ℂ)*character sDual label g)
  (hclass : ∀ z label,
    (character sDual label).twist ((lineEquiv z).comp (QuotientGroup.mk' N))=
      character sDual label → ∃ u : Ddual, Fdual u=u ∧ u*(iota z*sDual)*u⁻¹=sDual)
  (himage : ∀ z : ZD,
    (∃ u : Ddual, Fdual u=u ∧ u*(iota z*sDual)*u⁻¹=sDual) →
      ∃ a : FAComp.eqLocus (MonoidHom.id AComp), scalar a=z)
  (hscalar : Function.Injective scalar)
  (hRho : rho=character sDual (cusp,staircase))
  (hBoundary : CentralFixedBoundaryLaw)
  (omegaReg : Subgroup.center H)
  (hOmegaReg : (omegaReg : H)=volumeH (fun _ => 1))
  (hwordsReg : Function.Surjective (OddDOriginalDiagonalQuotientR57.centreWord zH omegaReg))
  (hFH : Function.Bijective FH) (hFT : Function.Bijective FT)
  (hFQ : Function.Bijective (quotientFrobenius j FH FT FZ hFZ hjF))
  (hLangH : ∀ h : H, ∃ a : H, FH a*a⁻¹=h)
  (hLangT : ∀ t : T, ∃ b : T, FT b*b⁻¹=t)
  {fk_K : Type*}
  [Field fk_K]
  (fk_f : ℕ)
  [ExpChar fk_K p]
  (fk_ζ : fk_K)
  (fk_hζ : IsPrimitiveRoot fk_ζ 8)
  (fk_hq : Odd (p ^ fk_f))
  (fk_c : ℕ)
  (fk_first : Fin (2 * s ^ 2))
  (fk_hc : 0 < fk_c)
  {fk_V : Type*}
  [AddCommGroup fk_V]
  [Module fk_K fk_V]
  (fk_B : Module.Basis (Index s fk_c) fk_K fk_V)
  (fk_Q : QuadraticForm fk_K fk_V)
  (fk_hQ : ∀ v, fk_Q v = ∑ i, (fk_B.repr v i) ^ 2)
  (fk_hPermQ : ∀ e : Equiv.Perm (Index s fk_c), ∀ v, fk_Q (fk_B.equiv fk_B e v) = fk_Q v)
  (fk_SO : Subgroup (fk_V ≃ₗ[fk_K] fk_V))
  (fk_hSO : ∀ e : fk_V ≃ₗ[fk_K] fk_V,
      e ∈ fk_SO ↔ (∀ v, fk_Q (e v) = fk_Q v) ∧ LinearMap.det e.toLinearMap = 1)
  (fk_reflection : Index s fk_c → fk_V ≃ₗ[fk_K] fk_V)
  (fk_hReflection : ∀ i j, fk_reflection i (fk_B j) =
      ((-1 : fk_K) ^ (if i = j then 1 else 0)) • fk_B j)
  {fk_A : Type*}
  [Ring fk_A]
  [Algebra fk_K fk_A]
  (fk_iota : fk_V →ₗ[fk_K] fk_A)
  (fk_hIota : Function.Injective fk_iota)
  (fk_hSquare : ∀ i, fk_iota (fk_B i) * fk_iota (fk_B i) = 1)
  (fk_hAnti : ∀ i j, i ≠ j → fk_iota (fk_B i) * fk_iota (fk_B j) = -(fk_iota (fk_B j) * fk_iota (fk_B i)))
  {fk_H : Type*}
  [Group fk_H]
  (fk_cliff : fk_H →* fk_A)
  (fk_hCliff : Function.Injective fk_cliff)
  (fk_zDual : Subgroup.center fk_H)
  (fk_hScalar : fk_cliff (fk_zDual : fk_H) = -1)
  (fk_natCover : fk_H →* fk_SO)
  (fk_hNatural : ∀ fk_b : fk_H, ∀ v : fk_V,
      fk_iota ((fk_natCover fk_b : fk_V ≃ₗ[fk_K] fk_V) v) = fk_cliff fk_b * fk_iota v * fk_cliff (fk_b⁻¹))
  (fk_hEvenWord : ∀ word : List (Index s fk_c), ∀ fk_b : fk_H, Even word.length →
      fk_cliff fk_b = (word.map (fun i => fk_iota (fk_B i))).prod →
      (fk_natCover fk_b : fk_V ≃ₗ[fk_K] fk_V) = (word.map fk_reflection).prod)
  (fk_b fk_T fk_bPrime : fk_H)
  (fk_R : Fin fk_c → fk_H)
  (fk_hB : fk_cliff fk_b = fk_iota (fk_B (.inl (fk_first, false))) * fk_iota (fk_B (.inl (fk_first, true))))
  (fk_hT : fk_cliff fk_T = (List.ofFn (fun i => fk_iota (fk_B (.inl (i, true))))).prod)
  (fk_hPrime : fk_cliff fk_bPrime = fk_iota (fk_B (.inl (fk_first, false))) ^ (fk_c % 2) *
      (List.ofFn (fun j => fk_iota (fk_B (.inr (j, true))))).prod)
  (fk_hFactor : ∀ j, fk_cliff (fk_R j) = algebraMap fk_K fk_A ((fk_ζ + fk_ζ⁻¹)⁻¹) *
      (1 + fk_iota (fk_B (.inr (j, false))) * fk_iota (fk_B (.inr (j, true)))))
  (fk_FqSpin : fk_H →* fk_H)
  (fk_Phi : fk_A →+* fk_A)
  (fk_hPhiScalar : ∀ u : fk_K, fk_Phi (algebraMap fk_K fk_A u) = algebraMap fk_K fk_A (u ^ (p ^ fk_f)))
  (fk_hPhiBasis : ∀ i, fk_Phi (fk_iota (fk_B i)) = fk_iota (fk_B i))
  (fk_hCliffF : ∀ u, fk_cliff (fk_FqSpin u) = fk_Phi (fk_cliff u))
  (fk_σ : fk_K →+* fk_K)
  (fk_hσ : ∀ u, fk_σ u = u ^ (p ^ fk_f))
  (fk_σV : fk_V →ₛₗ[fk_σ] fk_V)
  (fk_hσB : ∀ i, fk_σV (fk_B i) = fk_B i)
  (fk_FqNat : fk_SO →* fk_SO)
  (fk_hFqNat : ∀ t : fk_SO, ∀ v : fk_V,
      (fk_FqNat t : fk_V ≃ₗ[fk_K] fk_V) (fk_σV v) = fk_σV ((t : fk_V ≃ₗ[fk_K] fk_V) v))
  (fk_hCoverF : ∀ u, fk_natCover (fk_FqSpin u) = fk_FqNat (fk_natCover u))
  (fk_tNat : fk_SO)
  (fk_hS : fk_natCover (fk_T * (List.ofFn fk_R).prod) = fk_tNat)
  (fk_hSPlus : ∀ i, (fk_tNat : fk_V ≃ₗ[fk_K] fk_V) (fk_B (.inl (i, false))) = fk_B (.inl (i, false)))
  (fk_hSMinus : ∀ i, (fk_tNat : fk_V ≃ₗ[fk_K] fk_V) (fk_B (.inl (i, true))) = -fk_B (.inl (i, true)))
  (fk_hSE : ∀ j, (fk_tNat : fk_V ≃ₗ[fk_K] fk_V) (fk_B (.inr (j, false))) = -fk_B (.inr (j, true)))
  (fk_hSJ : ∀ j, (fk_tNat : fk_V ≃ₗ[fk_K] fk_V) (fk_B (.inr (j, true))) = fk_B (.inr (j, false)))
  {fk_D : Type*}
  [Group fk_D]
  (fk_pi : fk_SO →* fk_D)
  (fk_hPiMinus : ∀ z : fk_SO, (∀ v : fk_V, (z : fk_V ≃ₗ[fk_K] fk_V) v = -v) → fk_pi z = 1)
  (fk_sDual : fk_D)
  (fk_hParameter : fk_pi fk_tNat = fk_sDual)
  (fk_x : ℕ)
  (fk_tau : Bool)
  (fk_hCuspidal : fk_tau.toNat % 2 = (s + fk_c) % 2)
  (fk_hcase : fk_c % 2 = 0 ∨ fk_tau = true)
  (fk_F0Nat fk_FNat : fk_SO →* fk_SO)
  (fk_F : fk_D →* fk_D)
  (fk_hs4 : fk_sDual ^ 4 = 1)
  {fk_Dtilde : Type*}
  [Group fk_Dtilde]
  (fk_Ftilde : fk_Dtilde →* fk_Dtilde)
  (fk_q : fk_Dtilde →* fk_D)
  (fk_hfixedLift : ∀ fk_h : fk_D, fk_F fk_h = fk_h →
      ∃ hTilde : fk_Dtilde, fk_Ftilde hTilde = hTilde ∧ fk_q hTilde = fk_h)
  (fk_hkernelCentral : ∀ z : fk_Dtilde, fk_q z = 1 → ∀ t : fk_Dtilde, Commute z t)
  (fk_sTilde : fk_Dtilde)
  (fk_hqs : fk_q fk_sTilde = fk_sDual)
  (fk_hFsTilde : fk_Ftilde fk_sTilde = fk_sTilde)
  (fk_Rdual : Subgroup fk_Dtilde)
  [Finite fk_Rdual]
  (fk_hRdual : ∀ fk_x, fk_x ∈ fk_Rdual ↔ fk_Ftilde fk_x = fk_x)
  (fk_hcommon : Monoid.exponent fk_Rdual = Monoid.exponent G)
  (fk_Tdual : Subgroup fk_Dtilde)
  (fk_hsT : fk_sTilde ∈ fk_Tdual)
  (fk_hkernelT : fk_q.ker ≤ fk_Tdual)
  (fk_isMaxSplit : Subgroup fk_Dtilde → Prop)
  (fk_hTdual : fk_isMaxSplit fk_Tdual)
  (fk_hTtransport : ∀ fk_h : fk_Dtilde, fk_h ∈ fk_Rdual →
      (Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde)).map (MulAut.conj fk_h).toMonoidHom =
        Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde) →
      fk_isMaxSplit (fk_Tdual.map (MulAut.conj fk_h).toMonoidHom))
  (fk_hGM : ∀ T1 T2 : Subgroup fk_Dtilde, fk_isMaxSplit T1 → fk_isMaxSplit T2 →
      ∃ cR : fk_Dtilde, cR ∈ fk_Rdual ∧ cR ∈ Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
  {fk_O fk_J fk_HO fk_HJ : Type*}
  [Group fk_HO]
  [Group fk_HJ]
  [Finite fk_HJ]
  (fk_orthogonal : fk_O → Irr fk_HO)
  (fk_typeA : fk_J → Irr fk_HJ)
  (fk_hOrthogonal : Function.Injective fk_orthogonal)
  (fk_hTypeA : Function.Injective fk_typeA)
  (fk_graph : fk_O → fk_O)
  (fk_graphGroup : MulAut fk_HO)
  (fk_hGraph : ∀ v fk_x, fk_orthogonal (fk_graph v) fk_x = fk_orthogonal v (fk_graphGroup fk_x))
  (fk_dual : fk_J → fk_J)
  (fk_hDual : ∀ j fk_x, fk_typeA (fk_dual j) fk_x = fk_typeA j fk_x⁻¹)
  (fk_cusp : fk_O)
  (fk_staircase : fk_J)
  (fk_hCuspGraph : ∀ fk_x, fk_orthogonal fk_cusp (fk_graphGroup fk_x) = fk_orthogonal fk_cusp fk_x)
  (fk_hCuspRat : ∀ fk_x, ∃ a : ℚ, fk_orthogonal fk_cusp fk_x = (a : ℂ))
  (fk_hStaircaseRat : ∀ fk_x, ∃ a : ℚ, fk_typeA fk_staircase fk_x = (a : ℂ))
  (fk_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → fk_O → fk_O)
  (fk_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → fk_J → fk_J)
  (fk_coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → fk_O × fk_O × fk_J → fk_O × fk_O × fk_J)
  (fk_hCoefficientO : ∀ t v fk_x, fk_orthogonal (fk_coefficientO t v) fk_x = t (fk_orthogonal v fk_x))
  (fk_hCoefficientJ : ∀ t j fk_x, fk_typeA (fk_coefficientJ t j) fk_x = t (fk_typeA j fk_x))
  (fk_hCoefficientTuple : ∀ t (v w : fk_O) (j : fk_J),
      fk_coefficientTuple t (v, w, j) = (fk_coefficientO t v, fk_coefficientO t w, fk_coefficientJ t j))
  (fk_transport : fk_Dtilde → fk_O × fk_O × fk_J → fk_O × fk_O × fk_J)
  (fk_hTransport : ∀ n : fk_Dtilde, n ∈ fk_Rdual → n ∈ Subgroup.normalizer (fk_Tdual : Set fk_Dtilde) →
      (Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : fk_O × fk_O × fk_J,
        fk_transport n t =
          (if leftGraph then fk_graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then fk_graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then fk_dual t.2.2 else t.2.2))
  (fk_lineEquiv : ↥(fk_q.ker ⊓ fk_Rdual) ≃* (G ⧸ N →* ℂˣ))
  (fk_character : fk_Dtilde → fk_O × fk_O × fk_J → Irr G)
  (fk_hG : BrauerRealisationInput G)
  (fk_hN : BrauerRealisationInput N)
  (fk_z0 fk_omega : Subgroup.center N)
  (fk_hz02 : fk_z0 ^ 2 = 1)
  (fk_hz0ne : fk_z0 ≠ 1)
  (fk_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
  (fk_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (fk_r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime fk_r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ fk_r) →
      ∀ label, Irr.galoisConjugate fk_hG sigma0 (fk_character fk_sTilde label) =
        fk_character (fk_sTilde ^ fk_r) (fk_coefficientTuple tau0 label))
  (fk_hConjugation : ∀ t v n : fk_Dtilde,
      t ∈ fk_Tdual → v ∈ fk_Tdual → t ∈ fk_Rdual → v ∈ fk_Rdual → n ∈ fk_Rdual →
      n ∈ Subgroup.normalizer (fk_Tdual : Set fk_Dtilde) →
      Subgroup.centralizer ({t} : Set fk_Dtilde) = Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde) →
      Subgroup.centralizer ({v} : Set fk_Dtilde) = Subgroup.centralizer ({fk_sTilde} : Set fk_Dtilde) →
      n * t * n⁻¹ = v → ∀ label, fk_character v (fk_transport n label) = fk_character t label)
  (fk_hCentral : ∀ z : ↥(fk_q.ker ⊓ fk_Rdual), ∀ label,
      fk_character (fk_sTilde * z) label =
        (fk_character fk_sTilde label).twist ((fk_lineEquiv z).comp (QuotientGroup.mk' N)))
  (fk_hrho : rho = fk_character fk_sTilde (fk_cusp, fk_cusp, fk_staircase)),
    let fk_P := fk_reflection (.inl (fk_first, false))
    let fk_W : fk_V ≃ₗ[fk_K] fk_V := fk_B.equiv fk_B (Equiv.sumCongr
      (Equiv.prodCongrRight (fun _ : Fin (2 * s ^ 2) => Equiv.swap false true))
      (Equiv.refl _))
    let fk_k := fk_natCover fk_b
    let fk_h := fk_natCover fk_bPrime
    let fk_g : fk_V ≃ₗ[fk_K] fk_V := (fk_h : fk_V ≃ₗ[fk_K] fk_V) * fk_W
    let fk_r := ((p ^ fk_f - 1) / 2) % 2
    ∀ (fk_hF0 : ∀ z : fk_SO, (fk_F0Nat z : fk_V ≃ₗ[fk_K] fk_V) =
        (fk_P ^ fk_tau.toNat * (fk_k : fk_V ≃ₗ[fk_K] fk_V) ^ (s ^ 2 * fk_r)) *
          (fk_FqNat z : fk_V ≃ₗ[fk_K] fk_V) *
          (fk_P ^ fk_tau.toNat * (fk_k : fk_V ≃ₗ[fk_K] fk_V) ^ (s ^ 2 * fk_r))⁻¹)
      (fk_hF : ∀ z : fk_SO, (fk_FNat z : fk_V ≃ₗ[fk_K] fk_V) =
        ((fk_k : fk_V ≃ₗ[fk_K] fk_V) ^ fk_x * fk_g) * (fk_F0Nat z : fk_V ≃ₗ[fk_K] fk_V) *
          ((fk_k : fk_V ≃ₗ[fk_K] fk_V) ^ fk_x * fk_g)⁻¹)
      (fk_hFDual : ∀ z, fk_pi (fk_FNat z) = fk_F (fk_pi z)),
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
        beta.field = chi.field ⊔ cyclotomicField p ∧
    (∀ (d : O) (a : G),
      0 < Module.finrank ℂ (space chi.realization.representation
        (((U d).subgroupOf N).map (MulAut.conjNormal a).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal a) ((U d).subgroupOf N)
          (thetaInSubgroup N (U d) (hUN d) (theta d)))) →
      d = selected.val ∧ ∃ n : N, ((n : G) * g)⁻¹ * a ∈
        OrdinarySelectedPairInertiaR6.ambientPairStabilizer N Uin thetaN) := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares hCase
  intro hAbelian OComp RComp AComp _ _ _ iComp
  intro hiComp piComp rComp mComp eComp oddComp kComp gComp
  intro hikComp higComp hrComp hmComp heComp hrmComp hswapComp FbaseComp
  intro hFrComp hFmComp hFeComp FRComp FAComp xComp hFRComp hFAComp
  intro hcoordinates OL JL _ rows graphComp cusp staircase
  intro hrows hgraph hkComp ZD Ddual _ _ iota
  intro Fdual sDual lineEquiv scalar representative character hiota hfixedComp
  intro hcommComp hconjugation hcentralComp hclass himage hscalar hRho hBoundary
  intro omegaReg hOmegaReg hwordsReg hFH hFT hFQ hLangH hLangT
  intro fk_K _ fk_f _ fk_ζ fk_hζ fk_hq fk_c
  intro fk_first fk_hc fk_V _ _ fk_B fk_Q fk_hQ
  intro fk_hPermQ fk_SO fk_hSO fk_reflection fk_hReflection fk_A _ _
  intro fk_iota fk_hIota fk_hSquare fk_hAnti fk_H _ fk_cliff fk_hCliff
  intro fk_zDual fk_hScalar fk_natCover fk_hNatural fk_hEvenWord fk_b fk_T fk_bPrime
  intro fk_R fk_hB fk_hT fk_hPrime fk_hFactor fk_FqSpin fk_Phi fk_hPhiScalar
  intro fk_hPhiBasis fk_hCliffF fk_σ fk_hσ fk_σV fk_hσB fk_FqNat fk_hFqNat
  intro fk_hCoverF fk_tNat fk_hS fk_hSPlus fk_hSMinus fk_hSE fk_hSJ fk_D
  intro _ fk_pi fk_hPiMinus fk_sDual fk_hParameter fk_x fk_tau fk_hCuspidal
  intro fk_hcase fk_F0Nat fk_FNat fk_F fk_hs4 fk_Dtilde _ fk_Ftilde
  intro fk_q fk_hfixedLift fk_hkernelCentral fk_sTilde fk_hqs fk_hFsTilde fk_Rdual _
  intro fk_hRdual fk_hcommon fk_Tdual fk_hsT fk_hkernelT fk_isMaxSplit fk_hTdual fk_hTtransport
  intro fk_hGM fk_O fk_J fk_HO fk_HJ _ _ _
  intro fk_orthogonal fk_typeA fk_hOrthogonal fk_hTypeA fk_graph fk_graphGroup fk_hGraph fk_dual
  intro fk_hDual fk_cusp fk_staircase fk_hCuspGraph fk_hCuspRat fk_hStaircaseRat fk_coefficientO fk_coefficientJ
  intro fk_coefficientTuple fk_hCoefficientO fk_hCoefficientJ fk_hCoefficientTuple fk_transport fk_hTransport fk_lineEquiv fk_character
  intro fk_hG fk_hN fk_z0 fk_omega fk_hz02 fk_hz0ne fk_hcomplex fk_hSV
  intro fk_hConjugation fk_hCentral fk_hrho fk_P fk_W fk_k fk_h fk_g
  intro fk_r fk_hF0 fk_hF fk_hFDual
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult,
      hlower, hupper, hfiniteImage, hfiniteValues, hseparate, hreverse, hfield⟩ :=
    OddDOriginalY1SelectedACExactFieldR67.same_selected_case_C_exact_field
      (G := G) (rho := rho) (O := O) (r := r) (hr := hr)
      (s := s) (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc)
      (c0 := c0) (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor)
      (hY := hY) (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR) (hs := hs) (hCusp := hCusp) (hHook := hHook)
      (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi) (H := H)
      (T := T) (j := j) (FH := FH) (FT := FT) (FZ := FZ)
      (hFZ := hFZ) (hjF := hjF) (model := model) (hN := hN) (Ubar := Ubar)
      (hU := hU) (Pbar := Pbar) (EH := EH) (hEP := hEP) (hRadicalNormal := hRadicalNormal)
      (S := S) (Fq := Fq) (K := K) (lengths := lengths) (coeff := coeff)
      (hcoeff := hcoeff) (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount)
      (x := x) (y := y) (scale := scale) (hroot := hroot) (hj := hj)
      (p := p) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral)
      (hformula := hformula) (A := A) (zH := zH) (minusOne := minusOne) (volumeH := volumeH)
      (cliff := cliff) (generator := generator) (FA := FA) (delta := delta) (hVolume := hVolume)
      (hSigned := hSigned) (hzH := hzH) (hz := hz) (hnegative := hnegative) (hCase := hCase)
      (hcentre := hcentre) (hpsi := hpsi) (n := n) (hn := hn) (hChainDimension := hChainDimension)
      (hBlockMultiplicity := hBlockMultiplicity) (hX := hX) (blockEnum := blockEnum) (hSquares := hSquares) (fk_K := fk_K)
      (fk_f := fk_f) (fk_ζ := fk_ζ) (fk_hζ := fk_hζ) (fk_hq := fk_hq) (fk_c := fk_c)
      (fk_first := fk_first) (fk_hc := fk_hc) (fk_V := fk_V) (fk_B := fk_B) (fk_Q := fk_Q)
      (fk_hQ := fk_hQ) (fk_hPermQ := fk_hPermQ) (fk_SO := fk_SO) (fk_hSO := fk_hSO) (fk_reflection := fk_reflection)
      (fk_hReflection := fk_hReflection) (fk_A := fk_A) (fk_iota := fk_iota) (fk_hIota := fk_hIota) (fk_hSquare := fk_hSquare)
      (fk_hAnti := fk_hAnti) (fk_H := fk_H) (fk_cliff := fk_cliff) (fk_hCliff := fk_hCliff) (fk_zDual := fk_zDual)
      (fk_hScalar := fk_hScalar) (fk_natCover := fk_natCover) (fk_hNatural := fk_hNatural) (fk_hEvenWord := fk_hEvenWord) (fk_b := fk_b)
      (fk_T := fk_T) (fk_bPrime := fk_bPrime) (fk_R := fk_R) (fk_hB := fk_hB) (fk_hT := fk_hT)
      (fk_hPrime := fk_hPrime) (fk_hFactor := fk_hFactor) (fk_FqSpin := fk_FqSpin) (fk_Phi := fk_Phi) (fk_hPhiScalar := fk_hPhiScalar)
      (fk_hPhiBasis := fk_hPhiBasis) (fk_hCliffF := fk_hCliffF) (fk_σ := fk_σ) (fk_hσ := fk_hσ) (fk_σV := fk_σV)
      (fk_hσB := fk_hσB) (fk_FqNat := fk_FqNat) (fk_hFqNat := fk_hFqNat) (fk_hCoverF := fk_hCoverF) (fk_tNat := fk_tNat)
      (fk_hS := fk_hS) (fk_hSPlus := fk_hSPlus) (fk_hSMinus := fk_hSMinus) (fk_hSE := fk_hSE) (fk_hSJ := fk_hSJ)
      (fk_D := fk_D) (fk_pi := fk_pi) (fk_hPiMinus := fk_hPiMinus) (fk_sDual := fk_sDual) (fk_hParameter := fk_hParameter)
      (fk_x := fk_x) (fk_tau := fk_tau) (fk_hCuspidal := fk_hCuspidal) (fk_hcase := fk_hcase) (fk_F0Nat := fk_F0Nat)
      (fk_FNat := fk_FNat) (fk_F := fk_F) (fk_hs4 := fk_hs4) (fk_Dtilde := fk_Dtilde) (fk_Ftilde := fk_Ftilde)
      (fk_q := fk_q) (fk_hfixedLift := fk_hfixedLift) (fk_hkernelCentral := fk_hkernelCentral) (fk_sTilde := fk_sTilde) (fk_hqs := fk_hqs)
      (fk_hFsTilde := fk_hFsTilde) (fk_Rdual := fk_Rdual) (fk_hRdual := fk_hRdual) (fk_hcommon := fk_hcommon) (fk_Tdual := fk_Tdual)
      (fk_hsT := fk_hsT) (fk_hkernelT := fk_hkernelT) (fk_isMaxSplit := fk_isMaxSplit) (fk_hTdual := fk_hTdual) (fk_hTtransport := fk_hTtransport)
      (fk_hGM := fk_hGM) (fk_O := fk_O) (fk_J := fk_J) (fk_HO := fk_HO) (fk_HJ := fk_HJ)
      (fk_orthogonal := fk_orthogonal) (fk_typeA := fk_typeA) (fk_hOrthogonal := fk_hOrthogonal) (fk_hTypeA := fk_hTypeA) (fk_graph := fk_graph)
      (fk_graphGroup := fk_graphGroup) (fk_hGraph := fk_hGraph) (fk_dual := fk_dual) (fk_hDual := fk_hDual) (fk_cusp := fk_cusp)
      (fk_staircase := fk_staircase) (fk_hCuspGraph := fk_hCuspGraph) (fk_hCuspRat := fk_hCuspRat) (fk_hStaircaseRat := fk_hStaircaseRat) (fk_coefficientO := fk_coefficientO)
      (fk_coefficientJ := fk_coefficientJ) (fk_coefficientTuple := fk_coefficientTuple) (fk_hCoefficientO := fk_hCoefficientO) (fk_hCoefficientJ := fk_hCoefficientJ) (fk_hCoefficientTuple := fk_hCoefficientTuple)
      (fk_transport := fk_transport) (fk_hTransport := fk_hTransport) (fk_lineEquiv := fk_lineEquiv) (fk_character := fk_character) (fk_hG := fk_hG)
      (fk_hN := fk_hN) (fk_z0 := fk_z0) (fk_omega := fk_omega) (fk_hz02 := fk_hz02) (fk_hz0ne := fk_hz0ne)
      (fk_hcomplex := fk_hcomplex) (fk_hSV := fk_hSV) (fk_hConjugation := fk_hConjugation) (fk_hCentral := fk_hCentral) (fk_hrho := fk_hrho)
      (fk_hF0 := fk_hF0) (fk_hF := fk_hF) (fk_hFDual := fk_hFDual)
  obtain ⟨qC,xiC,gC,eC,hxiC,hthetaC,hgxiC,hxiOneC,hcoeffOneC,hxiDC,hrhoDC,
      hzeroC,hincC,hpacketC,hqC,hkerC,hTC,hevalC,hfibreC,heGivenC,hEvalC,
      htransportC,horbitC,hcanonicalC⟩ :=
    OddDOriginalY1CaseCLiteralPairOrbitsR67.original_same_selected_case_C_literal_pairs
      (G := G) (rho := rho) (O := O) (r := r)
      (hr := hr) (s := s) (Ac := Ac) (pc := pc)
      (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR) (hs := hs) (hCusp := hCusp)
      (hHook := hHook) (hg := hg) (hh := hh) (hOG := hOG)
      (hOH := hOH) (hJordan := hJordan) (N := N) (hUN := hUN)
      (chi := chi) (hchi := hchi) (H := H) (T := T)
      (j := j) (FH := FH) (FT := FT) (FZ := FZ)
      (hFZ := hFZ) (hjF := hjF) (model := model) (hN := hN)
      (Ubar := Ubar) (hU := hU) (Pbar := Pbar) (EH := EH)
      (hEP := hEP) (hRadicalNormal := hRadicalNormal) (S := S) (Fq := Fq)
      (K := K) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
      (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount)
      (x := x) (y := y) (scale := scale) (hroot := hroot)
      (hj := hj) (p := p) (psi := psi) (htwo := htwo)
      (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula) (A := A)
      (zH := zH) (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff)
      (generator := generator) (FA := FA) (delta := delta) (hVolume := hVolume)
      (hSigned := hSigned) (hzH := hzH) (hz := hz) (hnegative := hnegative)
      (hCase := hCase) (hAbelian := hAbelian) (OComp := OComp) (RComp := RComp)
      (AComp := AComp) (iComp := iComp) (hiComp := hiComp) (piComp := piComp)
      (rComp := rComp) (mComp := mComp) (eComp := eComp) (oddComp := oddComp)
      (kComp := kComp) (gComp := gComp) (hikComp := hikComp) (higComp := higComp)
      (hrComp := hrComp) (hmComp := hmComp) (heComp := heComp) (hrmComp := hrmComp)
      (hswapComp := hswapComp) (FbaseComp := FbaseComp) (hFrComp := hFrComp) (hFmComp := hFmComp)
      (hFeComp := hFeComp) (FRComp := FRComp) (FAComp := FAComp) (xComp := xComp)
      (hFRComp := hFRComp) (hFAComp := hFAComp) (hcoordinates := hcoordinates) (OL := OL)
      (JL := JL) (rows := rows) (graphComp := graphComp) (cusp := cusp)
      (staircase := staircase) (hrows := hrows) (hgraph := hgraph) (hkComp := hkComp)
      (ZD := ZD) (Ddual := Ddual) (iota := iota) (Fdual := Fdual)
      (sDual := sDual) (lineEquiv := lineEquiv) (scalar := scalar) (representative := representative)
      (character := character) (hiota := hiota) (hfixedComp := hfixedComp) (hcommComp := hcommComp)
      (hconjugation := hconjugation) (hcentralComp := hcentralComp) (hclass := hclass) (himage := himage)
      (hscalar := hscalar) (hRho := hRho) (hBoundary := hBoundary) (omegaReg := omegaReg)
      (hOmegaReg := hOmegaReg) (hwordsReg := hwordsReg) (hFH := hFH) (hFT := hFT)
      (hFQ := hFQ) (hLangH := hLangH) (hLangT := hLangT)
  have hfieldAt : chi = Irr.automorphism (MulAut.conjNormal g0) xiC :=
    (htransportC g0 chi hchi).mp hpos
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult,
    hlower, hupper, hfiniteImage, hfiniteValues, hseparate, hreverse, hfield, ?_⟩
  intro d a hpositive
  have hd : d = selected.val := (hcanonicalC d a hpositive).1
  subst d
  have ha : chi = Irr.automorphism (MulAut.conjNormal a) xiC :=
    (htransportC a chi hchi).mp hpositive
  exact ⟨rfl, (horbitC a g0).mp ((hfibreC a g0).mp (ha.symm.trans hfieldAt))⟩

end Feit.OddDOriginalY1CaseCSameFieldPairR67
