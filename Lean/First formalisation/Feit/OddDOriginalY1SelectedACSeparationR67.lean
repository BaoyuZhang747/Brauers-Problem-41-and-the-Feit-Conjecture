import Feit.OddDOriginalY1SelectedACFiniteValuesR67
import Feit.OddDOriginalProjectorLineR59

/-! Original A/C finite-projector separation for the GIVEN chi.
Reuse the SAME selected Taylor class, xi, g, lower equivalence, canonical beta
and finite image. The retained original A/C saturation and actual ordinary
restriction coefficients derive separation. No packet covariance, separation,
multiplicity, projector dimension or field outcome is a public input.
The original geometry, Galois packet preservation, full fields and actor/cover
remain separate. No Case-B argument is substituted. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1SelectedACSeparationR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2

open OddDOriginalProjectorSeparationR54

local macro "cachedProjectedTrace" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectedPacketR55
    `Feit.OddDOriginalProjectedPacketR55.projectedTrace)).raw⟩

local macro "cachedProjectedFormula" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectedPacketR55
    `Feit.OddDOriginalProjectedPacketR55.projected_trace_formula)).raw⟩

local macro "cachedProjectedSum" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectedPacketR55
    `Feit.OddDOriginalProjectedPacketR55.projected_pairing_sum)).raw⟩

local macro "cachedUnitCharacter" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectorLineR59
    `Feit.OddDOriginalProjectorLineR59.unitCharacter)).raw⟩

local macro "cachedUnitPairing" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectorLineR59
    `Feit.OddDOriginalProjectorLineR59.unit_pairing)).raw⟩

local macro "cachedProjectorOne" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalProjectorLineR59
    `Feit.OddDOriginalProjectorLineR59.projectorValue_one_eq_finrank)).raw⟩

local macro "cachedLiteralTransport" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedProjectorTransportR67
    `Feit.OddDOriginalY1SelectedProjectorTransportR67.literal_full_projector_transport)).raw⟩

private theorem actual_projector_dimension_sum
    {G N : Type} [Group G] [Group N] [Finite G] [Finite N]
    (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U) :
    (OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)).sum
      (fun tau z => z * (Module.finrank ℂ (space tau.realization.representation U theta) : ℤ)) =
      (Module.finrank ℂ (space (rho.realization.representation.comp i) U theta) : ℤ) := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  have hs := cachedProjectedSum U theta (1 : PUnit →* stabilizer U theta) cachedUnitCharacter v
  rw [OrdinaryVirtualExpansionR2.character_values, ← cachedProjectedFormula,
    cachedUnitPairing] at hs
  have hp (tau : Irr N) : characterInnerProduct (cachedUnitCharacter : PUnit → ℂ)
      (cachedProjectedTrace U theta (1 : PUnit →* stabilizer U theta) (tau : N → ℂ)) =
      (Module.finrank ℂ (space tau.realization.representation U theta) : ℂ) := by
    have ht := cachedProjectedFormula tau.realization.representation U theta
      (1 : PUnit →* stabilizer U theta)
    have hc := congrArg (cachedProjectedTrace U theta (1 : PUnit →* stabilizer U theta))
      tau.realization_character
    exact (congrArg (characterInnerProduct (cachedUnitCharacter : PUnit → ℂ))
      (ht.trans hc)).symm.trans (cachedUnitPairing tau.realization.representation U theta)
  simp_rw [hp] at hs
  change (∑ tau ∈ v.support, v tau *
    (Module.finrank ℂ (space tau.realization.representation U theta) : ℤ)) = _
  exact_mod_cast hs.symm

private theorem saturated_constituent_unique
    {G N : Type} [Group G] [Group N] [Finite G] [Finite N]
    (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
    (D : ℕ) (hD : 0 < D)
    (htotal : Module.finrank ℂ (space (rho.realization.representation.comp i) U theta) = D)
    (xi : Irr N) (hxi : Irr.LiesAbove i xi rho)
    (hxiD : Module.finrank ℂ (space xi.realization.representation U theta) = D)
    (tau : Irr N) (htau : Irr.LiesAbove i tau rho)
    (htauD : Module.finrank ℂ (space tau.realization.representation U theta) = D) :
    tau = xi := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  let m (eta : Irr N) : ℤ := Module.finrank ℂ (space eta.realization.representation U theta)
  have hv (eta : Irr N) : 0 ≤ v eta := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ eta
  have hm (eta : Irr N) : 0 ≤ m eta := Int.natCast_nonneg _
  have hvpair (eta : Irr N) : (v eta : ℂ) =
      characterInnerProduct (eta : N → ℂ) ((rho : G → ℂ) ∘ i) := by
    have h := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp i) eta
    change (v eta : ℂ) = characterInnerProduct (eta : N → ℂ)
      (rho.realization.character ∘ i) at h
    rwa [Irr.realization_character] at h
  have hnonzero (eta : Irr N) (heta : Irr.LiesAbove i eta rho) : v eta ≠ 0 := by
    intro hz
    apply heta
    rw [← hvpair, hz, Int.cast_zero]
  have hxine := hnonzero xi hxi
  have htaune := hnonzero tau htau
  have hxipos : 1 ≤ v xi := by have := hv xi; omega
  have htaupos : 1 ≤ v tau := by have := hv tau; omega
  have hxid : m xi = (D : ℤ) := by dsimp [m]; rw [hxiD]
  have htaud : m tau = (D : ℤ) := by dsimp [m]; rw [htauD]
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hs := actual_projector_dimension_sum i rho U theta
  rw [htotal] at hs
  change ∑ eta ∈ v.support, v eta * m eta = (D : ℤ) at hs
  by_contra hneq
  have hsub : ({xi, tau} : Finset (Irr N)) ⊆ v.support := by
    intro eta heta
    simp only [Finset.mem_insert, Finset.mem_singleton] at heta
    rcases heta with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr hxine
    · exact Finsupp.mem_support_iff.mpr htaune
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun eta _ _ => mul_nonneg (hv eta) (hm eta))
  have hpair : ∑ eta ∈ ({xi, tau} : Finset (Irr N)), v eta * m eta =
      v xi * m xi + v tau * m tau := by simp [Ne.symm hneq]
  rw [hpair, hs, hxid, htaud] at hsum
  have hxibound := mul_le_mul_of_nonneg_right hxipos (le_of_lt hDz)
  have htaubound := mul_le_mul_of_nonneg_right htaupos (le_of_lt hDz)
  linarith

private theorem same_conjugator_finite_separation
    {G B : Type} [Group G] [Finite G] [Group B]
    (N : Subgroup G) [N.Normal] (rho : Irr G) (xi chi : Irr N) (g : G)
    (U : Subgroup N) (theta : Irr U)
    (eM : originalLower U theta ≃*
      originalLower (U.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta))
    (f : B →* originalLower U theta)
    (hgxi : Irr.automorphism (MulAut.conjNormal g) xi = chi)
    (hdegree : (VirtualFiberProduct.pullbackIrr
      ((MulAut.conjNormal g).subgroupMap U).symm theta).degree = 1)
    (D : ℕ) (hD : 0 < D) (hxi : Irr.LiesAbove N.subtype xi rho)
    (hxiD : Module.finrank ℂ (space xi.realization.representation U theta) = D)
    (htotal : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype) U theta) = D)
    (hdim : Module.finrank ℂ (space xi.realization.representation U theta) =
      Module.finrank ℂ (space chi.realization.representation
        (U.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta))) :
    ∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
      (∀ b : B,
        projectorValue (U.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)
          tau (eM (f b)).val =
        projectorValue (U.map (MulAut.conjNormal g).toMonoidHom)
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)
          chi (eM (f b)).val) → tau = chi := by
  intro tau htau hequal
  let tau0 := Irr.automorphism (MulAut.conjNormal g⁻¹) tau
  have hforward : Irr.automorphism (MulAut.conjNormal g) tau0 = tau := by
    dsimp [tau0]
    rw [← Irr.automorphism_mul, ← map_mul, mul_inv_cancel, map_one, Irr.automorphism_one]
  have htau0 : Irr.LiesAbove N.subtype tau0 rho := by
    change characterInnerProduct (Irr.automorphism (MulAut.conjNormal g⁻¹) tau : N → ℂ)
      ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [OrdinaryCliffordOrbitR3.pairing_conjugate]
    exact htau
  obtain ⟨_, _, _, htransport⟩ := cachedLiteralTransport (MulAut.conjNormal g) tau0 tau U theta hforward
  have heone := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hequal 1)
  simp only [map_one, OneMemClass.coe_one] at heone
  have heoneDim :=
    (cachedProjectorOne (U.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)
      hdegree tau).symm.trans
      (heone.trans (cachedProjectorOne (U.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)
        hdegree chi))
  have htarget : Module.finrank ℂ (space tau.realization.representation
      (U.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)) =
      Module.finrank ℂ (space chi.realization.representation
        (U.map (MulAut.conjNormal g).toMonoidHom)
        (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap U).symm theta)) := by
    exact_mod_cast heoneDim
  have htauD := htransport.trans (htarget.trans (hdim.symm.trans hxiD))
  have hsame := saturated_constituent_unique N.subtype rho U theta D hD htotal xi hxi hxiD tau0 htau0 htauD
  calc
    tau = Irr.automorphism (MulAut.conjNormal g) tau0 := hforward.symm
    _ = Irr.automorphism (MulAut.conjNormal g) xi := congrArg (Irr.automorphism (MulAut.conjNormal g)) hsame
    _ = chi := hgxi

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
/-- Derived finite-projector separation for the SAME original Case A pair and GIVEN chi. -/
theorem same_selected_case_A_separation (hs : 2 ≤ s)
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
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        ∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares caseSign hCase
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues⟩ :=
    OddDOriginalY1SelectedACFiniteValuesR67.same_selected_case_A_finite_values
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
  have hsourcePositive : 0 < Module.finrank ℂ (space xi.realization.representation Uin thetaN) := by
    rw [hdim]
    exact hpos
  obtain ⟨hxiD, _, hrhoD, _⟩ :=
    OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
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
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan) caseSign hCase
  have hrhoN : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      Uin thetaN) = 2^(s-1) :=
    (finrank_space_eq rho.realization.representation N (U selected.val)
      (hUN selected.val) (theta selected.val)).trans hrhoD
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  exact ⟨himage, hvalues,
    same_conjugator_finite_separation N rho xi chi g0 Uin thetaN eM iE0 hgxi hthetaDegree
      (2^(s-1)) (pow_pos (by decide : 0 < (2 : ℕ)) _) hxi hxiD hrhoN hdim⟩


include hr hc hTaylor hY hTheta hGGGR in
/-- Derived finite-projector separation for the SAME original Case C pair and GIVEN chi. -/
theorem same_selected_case_C_separation (hs : 2 ≤ s)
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
        cyclotomicField p ≤ beta.field ∧ beta.field ≤ chi.field ⊔ cyclotomicField p ∧
        let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula;
        (∀ b : originalFixed EH FH,
          (eM (iE0 b)).val = (MulAut.conjNormal g)
            (spinIntoN j FH FT FZ hFZ hjF N model hN b.val)) ∧
        (∀ b : originalFixed EH FH, beta (eM (iE0 b)) ∈ cyclotomicField 4) ∧
        ∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
          (∀ b : originalFixed EH FH,
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              tau (eM (iE0 b)).val =
            projectorValue (Uin.map (MulAut.conjNormal g).toMonoidHom)
              (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)
              chi (eM (iE0 b)).val) → tau = chi := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative hPerfect hSimple hcentre hpsi n hn hChainDimension hBlockMultiplicity hX
  intro blockEnum hSquares hCase
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
      beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper,
      himage, hvalues⟩ :=
    OddDOriginalY1SelectedACFiniteValuesR67.same_selected_case_C_finite_values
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
  have hsourcePositive : 0 < Module.finrank ℂ (space xi.realization.representation Uin thetaN) := by
    rw [hdim]
    exact hpos
  obtain ⟨hxiD, _, hrhoD, _⟩ :=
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
  refine ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim, hirr,
    beta, hproper, hthetaDegree, hthetaField, hbetaTrace, hbetaDegree, hmult, hlower, hupper, ?_⟩
  let iE0 := lowerInclusion j FH FT FZ hFZ hjF N model hN Uin Ubar hU Pbar EH hEP
          lengths coeff hcoeff hodd piK piF rootCount x y scale hroot hj p psi htwo
          thetaN Xmatrix hcentral hformula
  exact ⟨himage, hvalues,
    same_conjugator_finite_separation N rho xi chi g0 Uin thetaN eM iE0 hgxi hthetaDegree
      (2^(s-1)) (pow_pos (by decide : 0 < (2 : ℕ)) _) hxi hxiD hrhoN hdim⟩


end Feit.OddDOriginalY1SelectedACSeparationR67
