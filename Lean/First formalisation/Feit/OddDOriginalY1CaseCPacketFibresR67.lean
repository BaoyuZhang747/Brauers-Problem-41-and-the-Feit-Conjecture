import Feit.OddDOriginalY1CaseAPacketFibresR67
import Feit.OddDOriginalCaseCSelfTwistsR67
import Feit.OddDOriginalCaseCDiagonalBoundaryR67

/-! Original y=1 Case C packet and canonical rational diagonal fibres.
The SAME Taylor-supported class and GIVEN chi produce xi and g internally.
Accepted C-case projector saturation and branch-neutral coefficient proofs
are reused. C5 uses the SAME original cusp parameter s and single q² label,
and derives selftwist2. C3 supplies the actual primal boundary, whose precise
GM119/positive Lang/model inputs remain explicit. Its cardinal2 is not an
identification with the distinct dual fixed-component group. Their derived
counts combine only through the actual restriction packet. No q, packet count,
coefficient one, free action or positive-pair orbit is an input. The same
component-equivariant Jordan family assignment is retained; identification
with another canonical choice is not supplied. Full actor remains separate.
-/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1CaseCPacketFibresR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3

open SourceSelectorCoverR2

open OddDOriginalCaseCCoinvariantsR67 OddDOriginalCaseCDiagonalBoundaryR67

local instance {H : Type} [Group H]
    (FZ : Subgroup.center H →* Subgroup.center H) : Group (CentreCoinvariants FZ) :=
  inferInstanceAs (Group (Subgroup.center H ⧸ (centreDifference FZ).range))

local macro "cachedSelectedSaturation" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseAPacketFibresR67
    `Feit.OddDOriginalY1CaseAPacketFibresR67.selected_projector_saturates_restriction)).raw⟩

local macro "cachedRestrictionCoefficient" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseAPacketFibresR67
    `Feit.OddDOriginalY1CaseAPacketFibresR67.restriction_coefficients_from_selected)).raw⟩

local macro "cachedPacketCountFromCoefficients" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0PacketFourR66
    `Feit.OddDOriginalY0PacketFourR66.packet_card_eq_selftwists_of_coefficients)).raw⟩

local macro "cachedActualQuotientFactor" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0DiagonalPacketR66
    `Feit.OddDOriginalY0DiagonalPacketR66.factor_actual_quotient)).raw⟩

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
theorem original_same_selected_case_C_packet_fibres (hs : 2 ≤ s)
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
  (hLangT : ∀ t : T, ∃ b : T, FT b*b⁻¹=t),
  let T0 := (rationalTorus j FH FT FZ hFZ hjF).range.comap model.toMonoidHom;
  ∃ q : G →* CentreCoinvariants FZ,
  ∃ xi : Irr N, ∃ g : G,
  ∃ e : CentreCoinvariants FZ ≃ OrdinaryCyclicPacketSumR6.Packet N rho,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 ∧
    (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
      characterInnerProduct (tau : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1) ∧
    Module.finrank ℂ (space xi.realization.representation Uin thetaN) = 2^(s-1) ∧
    Module.finrank ℂ (space (rho.realization.representation.comp N.subtype) Uin thetaN) = 2^(s-1) ∧
    (∀ c : O, c ≠ selected.val →
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 0) ∧
    (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
      (0 < Module.finrank ℂ (space tau.realization.representation Uin thetaN) ↔ tau = xi)) ∧
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) = 2 ∧
    Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
    (∀ a : G, (e (q a)).val = Irr.automorphism (MulAut.conjNormal a) xi) ∧
    (∀ a b : G, Irr.automorphism (MulAut.conjNormal a) xi =
      Irr.automorphism (MulAut.conjNormal b) xi ↔ q a = q b) ∧
    (e (q g)).val = chi ∧
    (∀ (a : G) (lift : H×T) (c : Subgroup.center H),
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) lift = (model a).val →
      (FH.prodMap FT) lift*lift⁻¹=OddDOriginalDiagonalQuotientR57.antidiagonal j c →
      q a=QuotientGroup.mk' (centreDifference FZ).range c) := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hCase hAbelian
  intro OComp RComp AComp _ _ _ iComp hiComp piComp rComp mComp eComp oddComp kComp gComp
  intro hikComp higComp hrComp hmComp heComp hrmComp hswapComp FbaseComp hFrComp hFmComp hFeComp
  intro FRComp FAComp xComp hFRComp hFAComp hcoordinates OL JL _ rows graphComp cusp staircase
  intro hrows hgraph hkComp ZD Ddual _ _ iota Fdual sDual lineEquiv scalar representative character
  intro hiota hfixedComp hcommComp hconjugation hcentralComp hclass himage hscalar hRho
  intro hBoundary omegaReg hOmegaReg hwordsReg hFH hFT hFQ hLangH hLangT T0
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim⟩ :=
    OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
  have hsourcePositive : 0 < Module.finrank ℂ (space xi.realization.representation Uin thetaN) := by
    rw [hdim]
    exact hpos
  obtain ⟨hxiD, _, hrhoD, hzero⟩ :=
    OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated
      (rho := rho) (O := O) (representative := r) (hrepresentative := hr) (s := s)
      (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc) (baseClass := c0)
      (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (UG := U) (thetaG := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
      (hGGGR := hGGGR) (N := N) (hUN := hUN) (chosen := selected.val) (j := j)
      (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
      (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
      (EH := EH) (hEP := hEP) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
      (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
      (y := y) (scale := scale) (hroot := hroot) (hj := hj) (p := p)
      (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
      (zH := zH) (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
      (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned) (chi := xi)
      (hAbove := hxi) (hzH := hzH) (hz := hz) (hnegative := hnegative) (hpos := hsourcePositive)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan) hCase
  have hrhoN : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      Uin thetaN) = 2^(s-1) :=
    (finrank_space_eq rho.realization.representation N (U selected.val)
      (hUN selected.val) (theta selected.val)).trans hrhoD
  have hD : 0 < 2^(s-1) := pow_pos (by decide : 0 < (2 : ℕ)) _
  obtain ⟨hxiOne, hother⟩ := cachedSelectedSaturation
    N.subtype rho Uin thetaN (2^(s-1)) hD hrhoN xi hxi hxiD
  have hcoeff (tau : Irr N) (htau : Irr.LiesAbove N.subtype tau rho) :
      characterInnerProduct (tau : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 :=
    cachedRestrictionCoefficient N rho xi hxi hxiOne tau htau
  have hpacket : Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) = 2 := by
    calc
      _ = Nat.card {ell : G ⧸ N →* ℂˣ //
          rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} :=
        cachedPacketCountFromCoefficients N rho hcoeff
      _ = 2 := by
        rw [hRho]
        exact (OddDOriginalCaseCSelfTwistsR67.original_case_C_selftwists
          iComp hiComp piComp rComp mComp eComp oddComp kComp gComp hikComp higComp
          hrComp hmComp heComp hrmComp hswapComp FbaseComp hFrComp hFmComp hFeComp
          FRComp FAComp xComp hFRComp hFAComp hcoordinates rows graphComp cusp staircase s hs
          hrows hgraph hkComp N iota Fdual sDual lineEquiv scalar representative character
          hiota hfixedComp hcommComp hconjugation hcentralComp hclass himage hscalar).2.2.2
  obtain ⟨q,hEval,hq,hker,hT,hcardD,_⟩ := original_case_C_diagonal_boundary
    hBoundary zH omegaReg minusOne volumeH cliff generator FH FA delta hVolume hzH hz
    FZ hFZ hOmegaReg hCase hwordsReg j FT hjF hFH hFT hFQ hLangH hLangT N model hN
  let xiPacket : OrdinaryCyclicPacketSumR6.Packet N rho := ⟨xi,hxi⟩
  obtain ⟨e, he⟩ := cachedActualQuotientFactor N T0 rho xiPacket q hq hker hT
    (hcardD.trans hpacket.symm)
  have heval (a : G) : (e (q a)).val = Irr.automorphism (MulAut.conjNormal a) xi := by
    exact congrArg Subtype.val (he a)
  have hfibre (a b : G) : Irr.automorphism (MulAut.conjNormal a) xi =
      Irr.automorphism (MulAut.conjNormal b) xi ↔ q a = q b := by
    constructor
    · intro hab
      apply e.injective
      apply Subtype.ext
      exact (heval a).trans (hab.trans (heval b).symm)
    · intro hab
      exact (heval a).symm.trans ((congrArg (fun d => (e d).val) hab).trans (heval b))
  have hinc (tau : Irr N) (htau : Irr.LiesAbove N.subtype tau rho) :
      0 < Module.finrank ℂ (space tau.realization.representation Uin thetaN) ↔ tau = xi := by
    constructor
    · intro hp
      by_contra hn
      rw [hother tau htau hn] at hp
      exact (Nat.lt_irrefl 0) hp
    · intro heq
      subst tau
      rw [hxiD]
      exact hD
  exact ⟨q,xi,g0,e,hxi,htheta,hgxi,hxiOne,hcoeff,hxiD,hrhoN,hzero,hinc,
    hpacket,hq,hker,hT,heval,hfibre,(heval g0).trans hgxi,hEval⟩

end Feit.OddDOriginalY1CaseCPacketFibresR67
