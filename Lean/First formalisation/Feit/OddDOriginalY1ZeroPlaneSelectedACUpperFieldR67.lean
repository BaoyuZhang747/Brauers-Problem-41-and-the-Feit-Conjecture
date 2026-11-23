import Feit.OddDOriginalY1ZeroPlaneSelectedACFieldR67
import Feit.OddDOriginalY1FourFixedPacketR67

/-! Original zero-plane A/C upper fields for the GIVEN chi and SAME beta.
The exact-field result is selected once. The literal Index(s,0) basis supplies
the small power of the SAME parameter; CF4-fixed coefficient automorphisms then
preserve its direct single-O packet through the SAME rational selected lift.
The retained finite-image field calculation gives both upper bounds, while
every original witness and exact-field conclusion is preserved.
Actual model/canonical-family/selected-lift applicability remains explicit.
No triple-family replacement, exceptional branch or full-actor claim is made. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1ZeroPlaneSelectedACUpperFieldR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2 OddDOriginalProjectorSeparationR54
open OddDOriginalY1NaturalInverterR67

local macro "cachedZeroSquare" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1ZeroPlanePacketR67
    `Feit.OddDOriginalY1ZeroPlanePacketR67.zero_plane_square)).raw⟩
local macro "cachedFourPower" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1FourFixedPacketR67
    `Feit.OddDOriginalY1FourFixedPacketR67.four_fixed_power_data)).raw⟩
local macro "cachedBetaProjectorValue" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedACUpperFieldR67
    `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_beta_projector_value)).raw⟩
local macro "cachedFiniteImageUpper" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedACUpperFieldR67
    `Feit.OddDOriginalY1SelectedACUpperFieldR67.same_finite_image_upper_field)).raw⟩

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
theorem same_selected_case_A_zero_plane_upper_field (hs : 2 ≤ s)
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
  {zp_K zp_V zp_H zp_D zp_Dtilde zp_HO zp_O : Type*}
  [Field zp_K] [AddCommGroup zp_V] [Module zp_K zp_V] [Group zp_H] [Group zp_D]
  [Group zp_Dtilde]   [Group zp_HO]
  (zp_B : Module.Basis (OddDOriginalY1NaturalInverterR67.Index s 0) zp_K zp_V)
  (zp_Q : QuadraticForm zp_K zp_V)
  (zp_hQ : ∀ v, zp_Q v = ∑ i, (zp_B.repr v i) ^ 2)
  (zp_SO : Subgroup (zp_V ≃ₗ[zp_K] zp_V))
  (zp_hSO : ∀ e : zp_V ≃ₗ[zp_K] zp_V,
    e ∈ zp_SO ↔ (∀ v, zp_Q (e v) = zp_Q v) ∧ LinearMap.det e.toLinearMap = 1)
  (zp_natCover : zp_H →* zp_SO) (zp_T : zp_H) (zp_tNat : zp_SO) (zp_hS : zp_natCover zp_T = zp_tNat)
  (zp_hSPlus : ∀ i, (zp_tNat : zp_V ≃ₗ[zp_K] zp_V) (zp_B (.inl (i, false))) = zp_B (.inl (i, false)))
  (zp_hSMinus : ∀ i, (zp_tNat : zp_V ≃ₗ[zp_K] zp_V) (zp_B (.inl (i, true))) = -zp_B (.inl (i, true)))
  (zp_pi : zp_SO →* zp_D) (zp_sDual : zp_D) (zp_hParameter : zp_pi zp_tNat = zp_sDual)
  (zp_F : zp_D →* zp_D) (zp_Ftilde : zp_Dtilde →* zp_Dtilde) (zp_q : zp_Dtilde →* zp_D)
  (zp_hqF : ∀ z, zp_q (zp_Ftilde z) = zp_F (zp_q z))
  (zp_sTilde : zp_Dtilde) (zp_hqs : zp_q zp_sTilde = zp_sDual) (zp_hFsTilde : zp_Ftilde zp_sTilde = zp_sTilde)
  (zp_R : Subgroup zp_Dtilde) (zp_hR : ∀ z, z ∈ zp_R ↔ zp_Ftilde z = z)
  (zp_z0 zp_omega : Subgroup.center N) (zp_hz02 : zp_z0 ^ 2 = 1) (zp_hz0ne : zp_z0 ≠ 1)
  (zp_orthogonal : zp_O → Irr zp_HO) (zp_hOrthogonal : Function.Injective zp_orthogonal)
  (zp_cusp : zp_O) (zp_hCuspRat : ∀ z, ∃ a : ℚ, zp_orthogonal zp_cusp z = (a : ℂ))
  (zp_coefficient : (ℂ ≃ₐ[ℚ] ℂ) → zp_O → zp_O)
  (zp_hCoefficient : ∀ tau label z,
    zp_orthogonal (zp_coefficient tau label) z = tau (zp_orthogonal label z))
  (zp_lineEquiv : ↥(zp_q.ker ⊓ zp_R) ≃* (G ⧸ N →* ℂˣ))
  (zp_character : zp_Dtilde → zp_O → Irr G)
  (zp_hG : BrauerRealisationInput G) (zp_hN : BrauerRealisationInput N)
  (zp_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
      ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (zp_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (b : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime b (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ b) →
    ∀ label, Irr.galoisConjugate zp_hG sigma0 (zp_character zp_sTilde label) =
      zp_character (zp_sTilde ^ b) (zp_coefficient tau0 label))
  (zp_hCentral : ∀ z : ↥(zp_q.ker ⊓ zp_R), ∀ label,
    zp_character (zp_sTilde * z) label =
      (zp_character zp_sTilde label).twist ((zp_lineEquiv z).comp (QuotientGroup.mk' N)))
   (zp_hrho : rho = zp_character zp_sTilde zp_cusp),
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
        chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 ∧
        beta.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares caseSign hCase
  intro zp_K zp_V zp_H zp_D zp_Dtilde zp_HO zp_O _
  intro _ _ _ _ _ _ zp_B zp_Q
  intro zp_hQ zp_SO zp_hSO zp_natCover zp_T zp_tNat zp_hS zp_hSPlus
  intro zp_hSMinus zp_pi zp_sDual zp_hParameter zp_F zp_Ftilde zp_q zp_hqF
  intro zp_sTilde zp_hqs zp_hFsTilde zp_R zp_hR zp_z0 zp_omega zp_hz02
  intro zp_hz0ne zp_orthogonal zp_hOrthogonal zp_cusp zp_hCuspRat zp_coefficient zp_hCoefficient zp_lineEquiv
  intro zp_character zp_hG zp_hN zp_hcomplex zp_hSV zp_hCentral zp_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate, hreverse, hexact⟩ :=
    Feit.OddDOriginalY1ZeroPlaneSelectedACFieldR67.same_selected_case_A_zero_plane_exact_field
      (G := G) (rho := rho) (O := O) (r := r)
      (hr := hr) (s := s) (Ac := Ac) (pc := pc)
      (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR) (hs := hs) (Dcusp := Dcusp)
      (DA := DA) (OG := OG) (OH := OH) (Ocusp := Ocusp)
      (g := g) (h := h) (c := c) (num := num)
      (den := den) (a := a) (hCusp := hCusp) (hHook := hHook)
      (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
      (hJordan := hJordan) (N := N) (hUN := hUN) (chi := chi)
      (hchi := hchi) (H := H) (T := T) (j := j)
      (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ)
      (hjF := hjF) (model := model) (hN := hN) (Ubar := Ubar)
      (hU := hU) (Pbar := Pbar) (EH := EH) (hEP := hEP)
      (hRadicalNormal := hRadicalNormal) (S := S) (Fq := Fq) (K := K)
      (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
      (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
      (y := y) (scale := scale) (hroot := hroot) (hj := hj)
      (p := p) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix)
      (hcentral := hcentral) (hformula := hformula) (A := A) (zH := zH)
      (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
      (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned)
      (hzH := hzH) (hz := hz) (hnegative := hnegative) (hPerfect := hPerfect)
      (hSimple := hSimple) (hcentre := hcentre) (hpsi := hpsi) (n := n)
      (hn := hn) (hChainDimension := hChainDimension) (hBlockMultiplicity := hBlockMultiplicity) (hX := hX)
      (blockEnum := blockEnum) (hSquares := hSquares) (caseSign := caseSign) (hCase := hCase)
      (zp_K := zp_K) (zp_V := zp_V) (zp_H := zp_H) (zp_D := zp_D)
      (zp_Dtilde := zp_Dtilde) (zp_HO := zp_HO) (zp_O := zp_O) (zp_B := zp_B)
      (zp_Q := zp_Q) (zp_hQ := zp_hQ) (zp_SO := zp_SO) (zp_hSO := zp_hSO)
      (zp_natCover := zp_natCover) (zp_T := zp_T) (zp_tNat := zp_tNat) (zp_hS := zp_hS)
      (zp_hSPlus := zp_hSPlus) (zp_hSMinus := zp_hSMinus) (zp_pi := zp_pi) (zp_sDual := zp_sDual)
      (zp_hParameter := zp_hParameter) (zp_F := zp_F) (zp_Ftilde := zp_Ftilde) (zp_q := zp_q)
      (zp_hqF := zp_hqF) (zp_sTilde := zp_sTilde) (zp_hqs := zp_hqs) (zp_hFsTilde := zp_hFsTilde)
      (zp_R := zp_R) (zp_hR := zp_hR) (zp_z0 := zp_z0) (zp_omega := zp_omega)
      (zp_hz02 := zp_hz02) (zp_hz0ne := zp_hz0ne) (zp_orthogonal := zp_orthogonal) (zp_hOrthogonal := zp_hOrthogonal)
      (zp_cusp := zp_cusp) (zp_hCuspRat := zp_hCuspRat) (zp_coefficient := zp_coefficient) (zp_hCoefficient := zp_hCoefficient)
      (zp_lineEquiv := zp_lineEquiv) (zp_character := zp_character) (zp_hG := zp_hG) (zp_hN := zp_hN)
      (zp_hcomplex := zp_hcomplex) (zp_hSV := zp_hSV) (zp_hCentral := zp_hCentral) (zp_hrho := zp_hrho)
  have hNat2 : zp_tNat ^ 2 = 1 :=
    cachedZeroSquare s zp_B zp_SO zp_tNat zp_hSPlus zp_hSMinus
  have hs2 : zp_sDual ^ 2 = 1 := by
    simpa only [map_pow, map_one, zp_hParameter] using congrArg zp_pi hNat2
  have hs4 : zp_sDual ^ 4 = 1 := by
    calc
      zp_sDual ^ 4 = (zp_sDual ^ 2) ^ 2 := pow_mul zp_sDual 2 2
      _ = 1 := by rw [hs2, one_pow]
  have hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate zp_hN sigma chi) rho := by
    intro sigma hfour
    obtain ⟨tau, hcompat⟩ := zp_hcomplex sigma
    have he : 0 < Monoid.exponent G :=
      Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    obtain ⟨b, hcop, hmod, hpower⟩ :=
      cachedFourPower (Monoid.exponent G) he sigma tau hcompat hfour
    have hsb : zp_sDual ^ b = zp_sDual := by
      rw [pow_eq_pow_mod b hs4, hmod, pow_one]
    let zRaw : zp_Dtilde := zp_sTilde⁻¹ * zp_sTilde ^ b
    have hqz : zp_q zRaw = 1 := by
      dsimp only [zRaw]
      rw [map_mul, map_inv, map_pow, zp_hqs, hsb, inv_mul_cancel]
    have hFz : zp_Ftilde zRaw = zRaw := by
      dsimp only [zRaw]
      rw [map_mul, map_inv, map_pow, zp_hFsTilde]
    let z : ↥(zp_q.ker ⊓ zp_R) := ⟨zRaw, hqz, (zp_hR zRaw).mpr hFz⟩
    have hprod : zp_sTilde * (z : zp_Dtilde) = zp_sTilde ^ b := by
      change zp_sTilde * (zp_sTilde⁻¹ * zp_sTilde ^ b) = zp_sTilde ^ b
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hcoeff : zp_coefficient tau zp_cusp = zp_cusp :=
      OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed zp_orthogonal
        zp_hOrthogonal tau (zp_coefficient tau) (zp_hCoefficient tau) zp_cusp zp_hCuspRat
    let nu : G →* ℂˣ := (zp_lineEquiv z).comp (QuotientGroup.mk' N)
    have hnu : ∀ n : N, nu n = 1 := by
      intro n
      change zp_lineEquiv z ((n : G) : G ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
    have htwist : Irr.galoisConjugate zp_hG sigma rho = rho.twist nu := by
      rw [zp_hrho]
      have hcentralTwist := zp_hCentral z zp_cusp
      rw [hprod] at hcentralTwist
      exact (zp_hSV sigma tau b hcompat hcop hpower zp_cusp).trans
        ((congrArg (zp_character (zp_sTilde ^ b)) hcoeff).trans hcentralTwist)
    exact (OriginalCentralTwistPacketR57.liesAbove_iff
      N zp_hG zp_hN sigma rho nu hnu htwist chi).mpr hchi
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hsmall := cachedFiniteImageUpper chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    zp_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (cachedBetaProjectorValue chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hupper hvalues hseparate hpacketFour
  exact ⟨himage, hvalues, hseparate, hreverse, hexact, hsmall.1, hsmall.2⟩


include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case C exact field for GIVEN chi and retained beta. -/
theorem same_selected_case_C_zero_plane_upper_field (hs : 2 ≤ s)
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
  {zp_K zp_V zp_H zp_D zp_Dtilde zp_HO zp_O : Type*}
  [Field zp_K] [AddCommGroup zp_V] [Module zp_K zp_V] [Group zp_H] [Group zp_D]
  [Group zp_Dtilde]   [Group zp_HO]
  (zp_B : Module.Basis (OddDOriginalY1NaturalInverterR67.Index s 0) zp_K zp_V)
  (zp_Q : QuadraticForm zp_K zp_V)
  (zp_hQ : ∀ v, zp_Q v = ∑ i, (zp_B.repr v i) ^ 2)
  (zp_SO : Subgroup (zp_V ≃ₗ[zp_K] zp_V))
  (zp_hSO : ∀ e : zp_V ≃ₗ[zp_K] zp_V,
    e ∈ zp_SO ↔ (∀ v, zp_Q (e v) = zp_Q v) ∧ LinearMap.det e.toLinearMap = 1)
  (zp_natCover : zp_H →* zp_SO) (zp_T : zp_H) (zp_tNat : zp_SO) (zp_hS : zp_natCover zp_T = zp_tNat)
  (zp_hSPlus : ∀ i, (zp_tNat : zp_V ≃ₗ[zp_K] zp_V) (zp_B (.inl (i, false))) = zp_B (.inl (i, false)))
  (zp_hSMinus : ∀ i, (zp_tNat : zp_V ≃ₗ[zp_K] zp_V) (zp_B (.inl (i, true))) = -zp_B (.inl (i, true)))
  (zp_pi : zp_SO →* zp_D) (zp_sDual : zp_D) (zp_hParameter : zp_pi zp_tNat = zp_sDual)
  (zp_F : zp_D →* zp_D) (zp_Ftilde : zp_Dtilde →* zp_Dtilde) (zp_q : zp_Dtilde →* zp_D)
  (zp_hqF : ∀ z, zp_q (zp_Ftilde z) = zp_F (zp_q z))
  (zp_sTilde : zp_Dtilde) (zp_hqs : zp_q zp_sTilde = zp_sDual) (zp_hFsTilde : zp_Ftilde zp_sTilde = zp_sTilde)
  (zp_R : Subgroup zp_Dtilde) (zp_hR : ∀ z, z ∈ zp_R ↔ zp_Ftilde z = z)
  (zp_z0 zp_omega : Subgroup.center N) (zp_hz02 : zp_z0 ^ 2 = 1) (zp_hz0ne : zp_z0 ≠ 1)
  (zp_orthogonal : zp_O → Irr zp_HO) (zp_hOrthogonal : Function.Injective zp_orthogonal)
  (zp_cusp : zp_O) (zp_hCuspRat : ∀ z, ∃ a : ℚ, zp_orthogonal zp_cusp z = (a : ℂ))
  (zp_coefficient : (ℂ ≃ₐ[ℚ] ℂ) → zp_O → zp_O)
  (zp_hCoefficient : ∀ tau label z,
    zp_orthogonal (zp_coefficient tau label) z = tau (zp_orthogonal label z))
  (zp_lineEquiv : ↥(zp_q.ker ⊓ zp_R) ≃* (G ⧸ N →* ℂˣ))
  (zp_character : zp_Dtilde → zp_O → Irr G)
  (zp_hG : BrauerRealisationInput G) (zp_hN : BrauerRealisationInput N)
  (zp_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    ∃ tau : ℂ ≃ₐ[ℚ] ℂ,
      ∀ z : cyclotomicClosure, (sigma z : ℂ) = tau (z : ℂ))
  (zp_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (tau0 : ℂ ≃ₐ[ℚ] ℂ) (b : ℕ),
    (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
    Nat.Coprime b (Monoid.exponent G) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ b) →
    ∀ label, Irr.galoisConjugate zp_hG sigma0 (zp_character zp_sTilde label) =
      zp_character (zp_sTilde ^ b) (zp_coefficient tau0 label))
  (zp_hCentral : ∀ z : ↥(zp_q.ker ⊓ zp_R), ∀ label,
    zp_character (zp_sTilde * z) label =
      (zp_character zp_sTilde label).twist ((zp_lineEquiv z).comp (QuotientGroup.mk' N)))
   (zp_hrho : rho = zp_character zp_sTilde zp_cusp),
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
        chi.field ≤ cyclotomicField p ⊔ cyclotomicField 4 ∧
        beta.field ≤ cyclotomicField p ⊔ cyclotomicField 4 := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares hCase
  intro zp_K zp_V zp_H zp_D zp_Dtilde zp_HO zp_O _
  intro _ _ _ _ _ _ zp_B zp_Q
  intro zp_hQ zp_SO zp_hSO zp_natCover zp_T zp_tNat zp_hS zp_hSPlus
  intro zp_hSMinus zp_pi zp_sDual zp_hParameter zp_F zp_Ftilde zp_q zp_hqF
  intro zp_sTilde zp_hqs zp_hFsTilde zp_R zp_hR zp_z0 zp_omega zp_hz02
  intro zp_hz0ne zp_orthogonal zp_hOrthogonal zp_cusp zp_hCuspRat zp_coefficient zp_hCoefficient zp_lineEquiv
  intro zp_character zp_hG zp_hN zp_hcomplex zp_hSV zp_hCentral zp_hrho
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues, hseparate, hreverse, hexact⟩ :=
    Feit.OddDOriginalY1ZeroPlaneSelectedACFieldR67.same_selected_case_C_zero_plane_exact_field
      (G := G) (rho := rho) (O := O) (r := r)
      (hr := hr) (s := s) (Ac := Ac) (pc := pc)
      (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR) (hs := hs) (Dcusp := Dcusp)
      (DA := DA) (OG := OG) (OH := OH) (Ocusp := Ocusp)
      (g := g) (h := h) (c := c) (num := num)
      (den := den) (a := a) (hCusp := hCusp) (hHook := hHook)
      (hg := hg) (hh := hh) (hOG := hOG) (hOH := hOH)
      (hJordan := hJordan) (N := N) (hUN := hUN) (chi := chi)
      (hchi := hchi) (H := H) (T := T) (j := j)
      (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ)
      (hjF := hjF) (model := model) (hN := hN) (Ubar := Ubar)
      (hU := hU) (Pbar := Pbar) (EH := EH) (hEP := hEP)
      (hRadicalNormal := hRadicalNormal) (S := S) (Fq := Fq) (K := K)
      (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
      (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
      (y := y) (scale := scale) (hroot := hroot) (hj := hj)
      (p := p) (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix)
      (hcentral := hcentral) (hformula := hformula) (A := A) (zH := zH)
      (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
      (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned)
      (hzH := hzH) (hz := hz) (hnegative := hnegative) (hPerfect := hPerfect)
      (hSimple := hSimple) (hcentre := hcentre) (hpsi := hpsi) (n := n)
      (hn := hn) (hChainDimension := hChainDimension) (hBlockMultiplicity := hBlockMultiplicity) (hX := hX)
      (blockEnum := blockEnum) (hSquares := hSquares) (hCase := hCase) (zp_K := zp_K)
      (zp_V := zp_V) (zp_H := zp_H) (zp_D := zp_D) (zp_Dtilde := zp_Dtilde)
      (zp_HO := zp_HO) (zp_O := zp_O) (zp_B := zp_B) (zp_Q := zp_Q)
      (zp_hQ := zp_hQ) (zp_SO := zp_SO) (zp_hSO := zp_hSO) (zp_natCover := zp_natCover)
      (zp_T := zp_T) (zp_tNat := zp_tNat) (zp_hS := zp_hS) (zp_hSPlus := zp_hSPlus)
      (zp_hSMinus := zp_hSMinus) (zp_pi := zp_pi) (zp_sDual := zp_sDual) (zp_hParameter := zp_hParameter)
      (zp_F := zp_F) (zp_Ftilde := zp_Ftilde) (zp_q := zp_q) (zp_hqF := zp_hqF)
      (zp_sTilde := zp_sTilde) (zp_hqs := zp_hqs) (zp_hFsTilde := zp_hFsTilde) (zp_R := zp_R)
      (zp_hR := zp_hR) (zp_z0 := zp_z0) (zp_omega := zp_omega) (zp_hz02 := zp_hz02)
      (zp_hz0ne := zp_hz0ne) (zp_orthogonal := zp_orthogonal) (zp_hOrthogonal := zp_hOrthogonal) (zp_cusp := zp_cusp)
      (zp_hCuspRat := zp_hCuspRat) (zp_coefficient := zp_coefficient) (zp_hCoefficient := zp_hCoefficient) (zp_lineEquiv := zp_lineEquiv)
      (zp_character := zp_character) (zp_hG := zp_hG) (zp_hN := zp_hN) (zp_hcomplex := zp_hcomplex)
      (zp_hSV := zp_hSV) (zp_hCentral := zp_hCentral) (zp_hrho := zp_hrho)
  have hNat2 : zp_tNat ^ 2 = 1 :=
    cachedZeroSquare s zp_B zp_SO zp_tNat zp_hSPlus zp_hSMinus
  have hs2 : zp_sDual ^ 2 = 1 := by
    simpa only [map_pow, map_one, zp_hParameter] using congrArg zp_pi hNat2
  have hs4 : zp_sDual ^ 4 = 1 := by
    calc
      zp_sDual ^ 4 = (zp_sDual ^ 2) ^ 2 := pow_mul zp_sDual 2 2
      _ = 1 := by rw [hs2, one_pow]
  have hpacketFour : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 4 → sigma z = z) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate zp_hN sigma chi) rho := by
    intro sigma hfour
    obtain ⟨tau, hcompat⟩ := zp_hcomplex sigma
    have he : 0 < Monoid.exponent G :=
      Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    obtain ⟨b, hcop, hmod, hpower⟩ :=
      cachedFourPower (Monoid.exponent G) he sigma tau hcompat hfour
    have hsb : zp_sDual ^ b = zp_sDual := by
      rw [pow_eq_pow_mod b hs4, hmod, pow_one]
    let zRaw : zp_Dtilde := zp_sTilde⁻¹ * zp_sTilde ^ b
    have hqz : zp_q zRaw = 1 := by
      dsimp only [zRaw]
      rw [map_mul, map_inv, map_pow, zp_hqs, hsb, inv_mul_cancel]
    have hFz : zp_Ftilde zRaw = zRaw := by
      dsimp only [zRaw]
      rw [map_mul, map_inv, map_pow, zp_hFsTilde]
    let z : ↥(zp_q.ker ⊓ zp_R) := ⟨zRaw, hqz, (zp_hR zRaw).mpr hFz⟩
    have hprod : zp_sTilde * (z : zp_Dtilde) = zp_sTilde ^ b := by
      change zp_sTilde * (zp_sTilde⁻¹ * zp_sTilde ^ b) = zp_sTilde ^ b
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hcoeff : zp_coefficient tau zp_cusp = zp_cusp :=
      OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed zp_orthogonal
        zp_hOrthogonal tau (zp_coefficient tau) (zp_hCoefficient tau) zp_cusp zp_hCuspRat
    let nu : G →* ℂˣ := (zp_lineEquiv z).comp (QuotientGroup.mk' N)
    have hnu : ∀ n : N, nu n = 1 := by
      intro n
      change zp_lineEquiv z ((n : G) : G ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff (n : G)).mpr n.property, map_one]
    have htwist : Irr.galoisConjugate zp_hG sigma rho = rho.twist nu := by
      rw [zp_hrho]
      have hcentralTwist := zp_hCentral z zp_cusp
      rw [hprod] at hcentralTwist
      exact (zp_hSV sigma tau b hcompat hcop hpower zp_cusp).trans
        ((congrArg (zp_character (zp_sTilde ^ b)) hcoeff).trans hcentralTwist)
    exact (OriginalCentralTwistPacketR57.liesAbove_iff
      N zp_hG zp_hN sigma rho nu hnu htwist chi).mpr hchi
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  have hsmall := cachedFiniteImageUpper chi
    (Uin.map (MulAut.conjNormal g0).toMonoidHom)
    (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
    zp_hN {tau | Irr.LiesAbove N.subtype tau rho} p beta
    (eM.toMonoidHom.comp iE0) hthetaField
    (cachedBetaProjectorValue chi
      (Uin.map (MulAut.conjNormal g0).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g0).subgroupMap Uin).symm thetaN)
      beta hirr hthetaDegree hbetaTrace)
    hupper hvalues hseparate hpacketFour
  exact ⟨himage, hvalues, hseparate, hreverse, hexact, hsmall.1, hsmall.2⟩

end Feit.OddDOriginalY1ZeroPlaneSelectedACUpperFieldR67
