import Feit.OddDOriginalY1ACProjectorR66
import Feit.OddDOriginalSpinRadicalProperR58
import Feit.GradedSelectorCharacterR2

/-! A canonical original lower character for the SAME chosen positive y1 A/C pair.
The actual equivariant Spin embedding transports the prescribed theta and
noncentral radical. Its proper lower subgroup and CFp are derived. The passed
A/C projector theorem supplies irreducibility and dimension; beta is its own
trace character. No degree, field, properness, beta or matched outcome is input.

The raw chain dimension and multiplicity assumptions concern the original
orthogonal model. Perfectness, simple central quotient and Carter3.6.8 at the
actual finite Spin group remain precise inputs. This does not construct a
positive pair for every GIVEN chi, prove a small chi field, or construct a cover.
-/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1ACCanonicalBetaR66
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3

private theorem canonical_beta_of_saturated
    {N : Type} [Group N] [Finite N] (chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (p d : ℕ) (hdegree : theta.degree = 1)
    (hfield : theta.field = cyclotomicField p)
    (hproper : originalLower U theta < ⊤)
    (hdim : Module.finrank ℂ (space chi.realization.representation U theta) = d)
    (hirr : Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta)) :
    ∃ beta : Irr (originalLower U theta),
      originalLower U theta < ⊤ ∧ theta.degree = 1 ∧ theta.field = cyclotomicField p ∧
      (∀ m, beta m =
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta).character m) ∧
      beta.degree = d ∧
      characterInnerProduct (beta : originalLower U theta → ℂ) (fun m => chi m.val) = 1 ∧
      cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  letI := hirr
  let beta := GradedSelectorCharacterR2.beta chi.realization.representation U theta
  have htrace (m : originalLower U theta) : beta m =
      (SourceSelectorCoverR2.betaRepresentation chi.realization.representation U theta).character m :=
    GradedSelectorCharacterR2.beta_apply chi.realization.representation U theta m
  have hb1 : beta 1 = (d : ℂ) := by
    rw [htrace, Representation.char_one, hdim]
  have hbdegree : beta.degree = d := by
    exact_mod_cast (Irr.apply_one beta).symm.trans hb1
  have hchar : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  have hmult : characterInnerProduct (beta : originalLower U theta → ℂ)
      (fun m => chi m.val) = 1 := by
    change characterInnerProduct
      (GradedSelectorCharacterR2.beta chi.realization.representation U theta : originalLower U theta → ℂ)
      ((chi : N → ℂ) ∘ (originalLower U theta).subtype) = 1
    rw [← hchar]
    exact GradedSelectorCharacterR2.multiplicity_one chi.realization.representation U theta
  have hbounds := GradedSelectorCharacterR2.beta_field_bounds
    chi.realization.representation U theta hdegree
  have hcharField : characterField chi.realization.representation.character = chi.field :=
    congrArg characterField hchar
  rw [hfield, hcharField] at hbounds
  exact ⟨beta,hproper,hdegree,hfield,htrace,hbdegree,hmult,hbounds.1,hbounds.2⟩

variable {H T G : Type} [Group H] [CommGroup T] [Group G] [Finite G]
  (rho : Irr G) (O : Set (ConjClasses G))

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
local instance : Fintype O := Fintype.ofFinite O

variable (representative : O → G)
  (hrepresentative : ∀ c, ConjClasses.mk (representative c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (baseClass : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac baseClass) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (UG : O → Subgroup G) (thetaG : ∀ c, Irr (UG c))
  (ell : ∀ c, UG c →* ℂˣ) (hTheta : ∀ c u, thetaG c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (UG c) (thetaG c))
  (N : Subgroup G) (hUN : ∀ c, UG c ≤ N) (chosen : O)

variable
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (UG chosen) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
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
    (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (UG chosen) N) Ubar hU u) =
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
  (chi : Irr N) (hAbove : Irr.LiesAbove N.subtype chi rho)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  (hpos : 0 < Module.finrank ℂ (space chi.realization.representation (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))))
  (hs : 2 ≤ s)
  {Dcusp DA OG OH Ocusp : ℚ[X]}
  {g h cuspFactors num den : List (ℕ × ℚ)} {aHook : ℕ}
  (hCusp : OriginalCuspInput s 2 Dcusp Ocusp cuspFactors)
  (hHook : OriginalHookInput DA aHook num den)
  (hg : ValidFactors g) (hh : ValidFactors h)
  (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
  (hJordan : Drho * OH = OG * Dcusp * DA)

variable [hPerfect : Group.IsPerfect N] [hSimple : IsSimpleGroup (N ⧸ Subgroup.center N)]
  (hcentre : OriginalFiniteCentreInput p FH) (hpsi : psi ≠ 1)
  (n : ℕ) (hn : 5 ≤ n) (hdim : ∑ v, lengths v = 2*n)
  (hmult : ∀ d, (Finset.univ.filter (fun v => lengths v = d)).card ≤ 2)
  (hX : Xmatrix = shiftOperator lengths Fq)

include hroot hj hformula htwo hPerfect hSimple hcentre hpsi hn hdim hmult hX in
private theorem original_pair_properties :
    (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).degree = 1 ∧ (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).field = cyclotomicField p ∧
      originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) < ⊤ := by
  let f := baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (UG chosen) N) Ubar hU
  have hfs : Function.Surjective f := by
    intro u
    have hu : u.val ∈ (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN) :=
      (congrArg (fun V : Subgroup N => u.val ∈ V) hU).mp u.property
    obtain ⟨v,hv,he⟩ := hu
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  have hvalue (u : originalU FH Ubar) :
      (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) (f u) =
        (OddDOriginalSpinRadicalThetaR58.theta lengths coeff hcoeff hodd FH Pbar Ubar
          piK piF rootCount x y scale hroot p psi u : ℂ) :=
    (hformula u).trans (OddDOriginalSpinRadicalThetaR58.theta_apply
      lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale hroot p psi htwo Xmatrix hX u).symm
  have hone : (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) 1 = 1 := by
    simpa only [map_one, Units.val_one] using hvalue 1
  have hdegree : (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).degree = 1 := by
    exact_mod_cast (Irr.apply_one (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))).symm.trans hone
  have hfield : (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).field = cyclotomicField p := by
    change characterField ((thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) : (Subgroup.subgroupOf (UG chosen) N) → ℂ) = _
    rw [← characterField_comp_eq_of_surjective ((thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) : (Subgroup.subgroupOf (UG chosen) N) → ℂ) f hfs]
    have heq : ((thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) : (Subgroup.subgroupOf (UG chosen) N) → ℂ) ∘ f =
        fun u => (OddDOriginalSpinRadicalThetaR58.theta lengths coeff hcoeff hodd FH Pbar Ubar
          piK piF rootCount x y scale hroot p psi u : ℂ) := funext hvalue
    rw [heq]
    exact OddDOriginalSpinRadicalThetaR58.theta_field lengths coeff hcoeff hodd FH Pbar Ubar
      piK piF rootCount x y scale hroot p psi hpsi htwo n hn hdim hmult
  have hp : IsPGroup p (Subgroup.subgroupOf (UG chosen) N) :=
    (originalU_isPGroup lengths coeff hcoeff hodd FH Pbar Ubar piK piF
      rootCount x y scale hroot p).of_surjective f hfs
  have hnc : ¬ (Subgroup.subgroupOf (UG chosen) N) ≤ Subgroup.center N := by
    intro hc
    apply originalU_noncentral lengths coeff hcoeff hodd FH Pbar Ubar piK piF
      rootCount x y scale hroot p hcentre htwo n hn hdim hmult
    intro u hu
    apply Subgroup.mem_center_iff.mpr
    intro v
    let i : fixedSpin FH →* N := spinIntoN j FH FT FZ hFZ hjF N model hN
    have hi : Function.Injective i :=
      (spinIntoN_bijective j FH FT FZ hFZ hjF N model hN hj).1
    have hcomm : i v * i u = i u * i v :=
      Subgroup.mem_center_iff.mp (hc (f ⟨u,hu⟩).property) (i v)
    exact hi ((map_mul i v u).trans (hcomm.trans (map_mul i u v).symm))
  exact ⟨hdegree,hfield,
    CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) p hp hnc⟩

include hrepresentative hc hTaylor hY hTheta hGGGR hRadicalNormal hEP hroot
  hj htwo hcentral hformula hVolume hSigned hAbove hzH hz hnegative hpos
  hs hCusp hHook hg hh hOG hOH hJordan hPerfect hSimple hcentre hpsi hn hdim hmult hX in
/-- The SAME chosen Case A projector defines its canonical character on a proper lower subgroup. -/
theorem case_A_y1_canonical_beta (a : ZMod 2) (hd : delta = fun _ => a) :
    ∃ beta : Irr (originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))),
      originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) < ⊤ ∧ (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).degree = 1 ∧ (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).field = cyclotomicField p ∧
      (∀ m, beta m =
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))).character m) ∧
      beta.degree = 2^(s-1) ∧
      characterInnerProduct (beta : originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) → ℂ) (fun m => chi m.val) = 1 ∧
      cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  have hsat := OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
    (rho := rho) (O := O) (representative := representative) (hrepresentative := hrepresentative) (s := s)
    (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc) (baseClass := baseClass)
    (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (UG := UG) (thetaG := thetaG) (ell := ell) (hTheta := hTheta) (opp := opp)
    (hGGGR := hGGGR) (N := N) (hUN := hUN) (chosen := chosen) (j := j)
    (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
    (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
    (EH := EH) (hEP := hEP) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
    (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
    (y := y) (scale := scale) (hroot := hroot) (hj := hj) (p := p)
    (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
    (zH := zH) (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
    (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned) (chi := chi)
    (hAbove := hAbove) (hzH := hzH) (hz := hz) (hnegative := hnegative) (hpos := hpos)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan) a hd
  obtain ⟨hdegree,hfield,hproper⟩ := original_pair_properties
    (UG := UG) (thetaG := thetaG) (N := N) (hUN := hUN) (chosen := chosen)
    (j := j) (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
    (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
    (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
    (piK := piK) (piF := piF) (rootCount := rootCount) (x := x) (y := y) (scale := scale)
    (hroot := hroot) (hj := hj) (p := p) (psi := psi) (htwo := htwo)
    (Xmatrix := Xmatrix) (hformula := hformula) (hcentre := hcentre) (hpsi := hpsi)
    (n := n) (hn := hn) (hdim := hdim) (hmult := hmult) (hX := hX)
  exact canonical_beta_of_saturated chi (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) p (2^(s-1))
    hdegree hfield hproper hsat.1 hsat.2.1

include hrepresentative hc hTaylor hY hTheta hGGGR hRadicalNormal hEP hroot
  hj htwo hcentral hformula hVolume hSigned hAbove hzH hz hnegative hpos
  hs hCusp hHook hg hh hOG hOH hJordan hPerfect hSimple hcentre hpsi hn hdim hmult hX in
/-- The SAME chosen Case C projector defines its canonical character on a proper lower subgroup. -/
theorem case_C_y1_canonical_beta (hd : (∑ k, delta k) = 1) :
    ∃ beta : Irr (originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))),
      originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) < ⊤ ∧ (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).degree = 1 ∧ (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)).field = cyclotomicField p ∧
      (∀ m, beta m =
        (SourceSelectorCoverR2.betaRepresentation chi.realization.representation (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen))).character m) ∧
      beta.degree = 2^(s-1) ∧
      characterInnerProduct (beta : originalLower (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) → ℂ) (fun m => chi m.val) = 1 ∧
      cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p := by
  have hsat := OddDOriginalY1ACProjectorR66.case_C_y1_projector_saturated
    (rho := rho) (O := O) (representative := representative) (hrepresentative := hrepresentative) (s := s)
    (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc) (baseClass := baseClass)
    (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (UG := UG) (thetaG := thetaG) (ell := ell) (hTheta := hTheta) (opp := opp)
    (hGGGR := hGGGR) (N := N) (hUN := hUN) (chosen := chosen) (j := j)
    (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
    (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
    (EH := EH) (hEP := hEP) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
    (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
    (y := y) (scale := scale) (hroot := hroot) (hj := hj) (p := p)
    (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
    (zH := zH) (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
    (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned) (chi := chi)
    (hAbove := hAbove) (hzH := hzH) (hz := hz) (hnegative := hnegative) (hpos := hpos)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan) hd
  obtain ⟨hdegree,hfield,hproper⟩ := original_pair_properties
    (UG := UG) (thetaG := thetaG) (N := N) (hUN := hUN) (chosen := chosen)
    (j := j) (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
    (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
    (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff) (hodd := hodd)
    (piK := piK) (piF := piF) (rootCount := rootCount) (x := x) (y := y) (scale := scale)
    (hroot := hroot) (hj := hj) (p := p) (psi := psi) (htwo := htwo)
    (Xmatrix := Xmatrix) (hformula := hformula) (hcentre := hcentre) (hpsi := hpsi)
    (n := n) (hn := hn) (hdim := hdim) (hmult := hmult) (hX := hX)
  exact canonical_beta_of_saturated chi (Subgroup.subgroupOf (UG chosen) N) (thetaInSubgroup N (UG chosen) (hUN chosen) (thetaG chosen)) p (2^(s-1))
    hdegree hfield hproper hsat.1 hsat.2.1

end Feit.OddDOriginalY1ACCanonicalBetaR66
