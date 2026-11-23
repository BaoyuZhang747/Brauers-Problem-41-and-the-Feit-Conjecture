import Feit.OddDOriginalY1SelectedProjectorTransportR67
import Feit.OddDOriginalY1ACCanonicalBetaR66
import Feit.MatchedTensorNormal

/-! Original A/C callers on the SAME Taylor-selected class and GIVEN character.
Raw geometry is scoped after the constructed selected/Uin/thetaN lets. The
accepted producer supplies xi,g and the literal full-projector transport; its
dimension equality derives source positivity. The accepted A/C theorem supplies
beta0 on that source projector. Its transported trace derives irreducibility and
the canonical lower character for the GIVEN chi. No chosen-class, positivity,
projector irreducibility, dimension, trace, beta or field outcome is input.
A/C branch conditions and all precise original raw applicability remain explicit;
Case B, reverse/small fields, pair incidence, full actor and cover stay separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1SelectedACCanonicalBetaR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3

open SourceSelectorCoverR2

private theorem canonical_beta_on_literal_image
    {N : Type} [Group N] [Finite N]
    (a : MulAut N) (xi chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (p d : ℕ)
    (eM : originalLower U theta ≃*
      originalLower (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta))
    (hval : ∀ m, (eM m).val = a m.val)
    (htrace : ∀ m, (betaRepresentation xi.realization.representation U theta).character m =
      (betaRepresentation chi.realization.representation (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)).character (eM m))
    (beta0 : Irr (originalLower U theta))
    (hproper0 : originalLower U theta < ⊤)
    (hthetaDegree : theta.degree = 1) (hthetaField : theta.field = cyclotomicField p)
    (hbetaTrace : ∀ m, beta0 m = (betaRepresentation xi.realization.representation U theta).character m)
    (hbetaDegree : beta0.degree = d) :
    Representation.IsIrreducible (betaRepresentation chi.realization.representation
      (U.map a.toMonoidHom) (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)) ∧
    ∃ beta : Irr (originalLower (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)),
      originalLower (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta) < ⊤ ∧
      (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta).degree = 1 ∧
      (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta).field = cyclotomicField p ∧
      (∀ m, beta m = (betaRepresentation chi.realization.representation (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)).character m) ∧
      beta.degree = d ∧
      characterInnerProduct (beta : originalLower (U.map a.toMonoidHom)
        (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta) → ℂ)
        (fun m => chi m.val) = 1 ∧
      cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  let U' := U.map a.toMonoidHom
  let theta' : Irr U' := VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta
  let targetR := betaRepresentation chi.realization.representation U' theta'
  let transported := VirtualFiberProduct.pullbackIrr eM.symm beta0
  have htransported (m : originalLower U' theta') : transported m = targetR.character m := by
    calc
      transported m = beta0 (eM.symm m) := VirtualFiberProduct.pullbackIrr_apply eM.symm beta0 m
      _ = (betaRepresentation xi.realization.representation U theta).character (eM.symm m) :=
        hbetaTrace (eM.symm m)
      _ = targetR.character (eM (eM.symm m)) := htrace (eM.symm m)
      _ = targetR.character m := congrArg targetR.character (eM.apply_symm_apply m)
  have hreal : transported.realization.representation.character =
      (transported : originalLower U' theta' → ℂ) := transported.realization_character
  letI : Representation.IsIrreducible transported.realization.representation :=
    transported.realization.irreducible
  letI : Representation.IsIrreducible targetR :=
    MatchedTensorNormal.isIrreducible_of_character_eq transported.realization.representation
      targetR (hreal.trans (funext htransported))
  let beta := GradedSelectorCharacterR2.beta chi.realization.representation U' theta'
  have hbetaTrace' (m : originalLower U' theta') : beta m = targetR.character m :=
    GradedSelectorCharacterR2.beta_apply chi.realization.representation U' theta' m
  have hbeta : beta = transported := by
    apply Irr.ext
    intro m
    exact (hbetaTrace' m).trans (htransported m).symm
  have hdegree : beta.degree = d := by
    calc
      beta.degree = transported.degree := congrArg Irr.degree hbeta
      _ = beta0.degree := VirtualFiberProduct.pullbackIrr_degree eM.symm beta0
      _ = d := hbetaDegree
  have hthetaDegree' : theta'.degree = 1 :=
    (VirtualFiberProduct.pullbackIrr_degree (a.subgroupMap U).symm theta).trans hthetaDegree
  have hthetaField' : theta'.field = cyclotomicField p :=
    (VirtualCentralizer.pullbackIrr_field (a.subgroupMap U).symm theta).trans hthetaField
  have hproper : originalLower U' theta' < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    apply (ne_of_lt hproper0)
    apply top_unique
    intro n _
    let y : originalLower U' theta' := ⟨a n, by rw [ht]; trivial⟩
    obtain ⟨m, hm⟩ := eM.surjective y
    have hmn : m.val = n := a.injective ((hval m).symm.trans (congrArg Subtype.val hm))
    rw [← hmn]
    exact m.property
  have hchar : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  have hmult : characterInnerProduct (beta : originalLower U' theta' → ℂ)
      (fun m => chi m.val) = 1 := by
    change characterInnerProduct
      (GradedSelectorCharacterR2.beta chi.realization.representation U' theta' : originalLower U' theta' → ℂ)
      ((chi : N → ℂ) ∘ (originalLower U' theta').subtype) = 1
    rw [← hchar]
    exact GradedSelectorCharacterR2.multiplicity_one chi.realization.representation U' theta'
  have hbounds := GradedSelectorCharacterR2.beta_field_bounds chi.realization.representation
    U' theta' hthetaDegree'
  have hcharField : characterField chi.realization.representation.character = chi.field :=
    congrArg characterField hchar
  have hlower : cyclotomicField p ≤ beta.field :=
    hthetaField'.symm.le.trans hbounds.1
  have hupper : beta.field ≤ chi.field ⊔ cyclotomicField p := by
    calc
      beta.field ≤ characterField chi.realization.representation.character ⊔ theta'.field := hbounds.2
      _ = chi.field ⊔ cyclotomicField p := congrArg₂ (fun x y => x ⊔ y) hcharField hthetaField'
  exact ⟨inferInstance,beta,hproper,hthetaDegree',hthetaField',hbetaTrace',hdegree,
    hmult,hlower,hupper⟩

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
/-- Original SAME-selected Case A full-projector and canonical-beta application. -/
theorem same_selected_case_A_canonical_beta (hs : 2 ≤ s)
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
  (caseSign : ZMod 2) (hCase : delta = fun _ => caseSign),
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
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro caseSign hCase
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
  obtain ⟨beta0, hproper0, hdegree0, hfield0, htrace0, hbetaDegree0, _⟩ :=
    OddDOriginalY1ACCanonicalBetaR66.case_A_y1_canonical_beta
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
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (hcentre := hcentre) (hpsi := hpsi) (n := n) (hn := hn)
      (hdim := hChainDimension) (hmult := hBlockMultiplicity) (hX := hX) caseSign hCase
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, ?_⟩
  exact canonical_beta_on_literal_image (MulAut.conjNormal g0) xi chi Uin thetaN p (2^(s-1))
    eM hval htrace beta0 hproper0 hdegree0 hfield0 htrace0 hbetaDegree0

include hr hc hTaylor hY hTheta hGGGR in
/-- Original SAME-selected Case C full-projector and canonical-beta application. -/
theorem same_selected_case_C_canonical_beta (hs : 2 ≤ s)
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
  (hCase : (∑ k, delta k) = 1),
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
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro hCase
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
  obtain ⟨beta0, hproper0, hdegree0, hfield0, htrace0, hbetaDegree0, _⟩ :=
    OddDOriginalY1ACCanonicalBetaR66.case_C_y1_canonical_beta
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
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (hcentre := hcentre) (hpsi := hpsi) (n := n) (hn := hn)
      (hdim := hChainDimension) (hmult := hBlockMultiplicity) (hX := hX) hCase
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, ?_⟩
  exact canonical_beta_on_literal_image (MulAut.conjNormal g0) xi chi Uin thetaN p (2^(s-1))
    eM hval htrace beta0 hproper0 hdegree0 hfield0 htrace0 hbetaDegree0

end Feit.OddDOriginalY1SelectedACCanonicalBetaR67
