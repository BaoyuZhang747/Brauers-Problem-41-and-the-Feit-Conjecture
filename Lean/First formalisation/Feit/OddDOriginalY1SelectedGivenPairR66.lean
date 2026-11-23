import Feit.OddDOriginalY1CaseBSaturationR66

/-! The GIVEN y1 character over the SAME constructed supported class.
The selector is literally CaseBSaturation.supportedClass with the original
Taylor arguments. Its stored positivity yields a supported xi; ordinary
Clifford conjugacy supplies g for the GIVEN chi. Both LiesAbove facts and
the character equality are retained alongside the explicit image pair.
No class, xi, conjugator, positivity or projector dimension is supplied.
Raw A/B/C classification and transport of its geometric/lower dictionary,
beta fields, full actor and cover remain separate original applications. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY1SelectedGivenPairR66

open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

private theorem pairing_eq_finrank {N V : Type} [Group N] [Finite N]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ N V) (U : Subgroup N) (theta : Irr U)
    (hOne : theta 1 = 1) :
    characterInnerProduct (theta : U → ℂ) (fun u : U => R.character u.val) =
      (Module.finrank ℂ (space R U theta) : ℂ) := by
  letI : Fintype U := Fintype.ofFinite U
  have ht := character_formula R U theta 1
  have ht' : (Module.finrank ℂ (space R U theta) : ℂ) =
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, theta u⁻¹ * R.character (u : N) := by
    simpa only [Representation.char_one, map_one, one_mul, hOne, one_div] using ht
  simpa only [characterInnerProduct, mul_comm] using ht'.symm

private theorem exists_supported_constituent {G N U : Type}
    [Group G] [Group N] [Group U] [Finite G] [Finite N] [Finite U]
    (i : N →* G) (j : U →* N) (rho : Irr G) (eta : Irr U)
    (hne : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) ≠ 0) :
    ∃ xi : Irr N, Irr.LiesAbove i xi rho ∧ Irr.LiesAbove j eta xi := by
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  have hv : VirtualCharacter.character v = (rho : G → ℂ) ∘ i := by
    rw [OrdinaryVirtualExpansionR2.character_values]
    change rho.realization.character ∘ i = _
    rw [Irr.realization_character]
  have hs := OrdinarySelectedPacketR6.pairing_virtual_sum j eta v
  have hsum : v.sum (fun xi z => (z : ℂ) *
      characterInnerProduct (eta : U → ℂ) ((xi : N → ℂ) ∘ j)) ≠ 0 := by
    rw [← hs, hv]
    exact hne
  change (∑ xi ∈ v.support, (v xi : ℂ) *
    characterInnerProduct (eta : U → ℂ) ((xi : N → ℂ) ∘ j)) ≠ 0 at hsum
  obtain ⟨xi, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hcoeff := (mul_ne_zero_iff.mp hterm).1
  have hpair := (mul_ne_zero_iff.mp hterm).2
  refine ⟨xi, ?_, hpair⟩
  have hp := OrdinaryVirtualExpansionR2.coefficient_pairing
    (rho.realization.representation.comp i) xi
  change (v xi : ℂ) = characterInnerProduct (xi : N → ℂ)
    (rho.realization.character ∘ i) at hp
  rw [Irr.realization_character] at hp
  change characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ i) ≠ 0
  rw [← hp]
  exact hcoeff

private theorem positive_after_automorphism {N : Type} [Group N] [Finite N]
    (a : MulAut N) (xi chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hOne : theta 1 = 1) (heta : Irr.LiesAbove U.subtype theta xi)
    (hchi : Irr.automorphism a xi = chi) :
    0 < Module.finrank ℂ (space chi.realization.representation
      (U.map a.toMonoidHom)
      (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)) := by
  let e : U ≃* U.map a.toMonoidHom := a.subgroupMap U
  let eta : Irr (U.map a.toMonoidHom) := VirtualFiberProduct.pullbackIrr e.symm theta
  have hp := VirtualFiberProduct.pairing_comp_equiv e
    (eta : U.map a.toMonoidHom → ℂ) (fun u : U.map a.toMonoidHom => chi u.val)
  have htheta : (fun u : U => eta (e u)) = (theta : U → ℂ) := by
    funext u
    change (VirtualFiberProduct.pullbackIrr e.symm theta) (e u) = theta u
    rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
  have hchar : (fun u : U => chi (e u).val) = (fun u : U => xi u.val) := by
    funext u
    rw [← hchi, Irr.automorphism_apply]
    change xi (a.symm (a u.val)) = xi u.val
    rw [a.symm_apply_apply]
  rw [htheta, hchar] at hp
  have hpair : characterInnerProduct (eta : U.map a.toMonoidHom → ℂ)
      (fun u : U.map a.toMonoidHom => chi u.val) ≠ 0 := by
    rw [← hp]
    exact heta
  have hOne' : eta 1 = 1 := by
    change (VirtualFiberProduct.pullbackIrr e.symm theta) 1 = 1
    rw [VirtualFiberProduct.pullbackIrr_apply, map_one, hOne]
  have hdim := pairing_eq_finrank chi.realization.representation
    (U.map a.toMonoidHom) eta hOne'
  have hchar' : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  rw [hchar'] at hdim
  have hdimne : Module.finrank ℂ
      (space chi.realization.representation (U.map a.toMonoidHom) eta) ≠ 0 := by
    intro hz
    apply hpair
    rw [hdim, hz, Nat.cast_zero]
  exact Nat.pos_of_ne_zero hdimne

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
/-- Retain the exact supportedClass, a supported xi and its conjugator to
the GIVEN chi, with both restriction facts and the positive image pair. -/
theorem original_y1_same_selected_given_pair (hs : 2 ≤ s)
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
  ∃ xi : Irr N, ∃ g : G,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    0 < Module.finrank ℂ (space chi.realization.representation
      (Uin.map (MulAut.conjNormal g).toMonoidHom)
      (VirtualFiberProduct.pullbackIrr
        ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) := by
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
  let Uin : Subgroup N := (U selected.val).subgroupOf N
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val)
  have hposN : 0 < Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) Uin thetaN) := by
    rw [finrank_space_eq rho.realization.representation N (U selected.val)
      (hUN selected.val) (theta selected.val)]
    exact selected.property
  have hOne : thetaN 1 = 1 := by
    change (VirtualFiberProduct.pullbackIrr
      (Subgroup.subgroupOfEquivOfLe (hUN selected.val)) (theta selected.val)) 1 = 1
    rw [VirtualFiberProduct.pullbackIrr_apply, map_one, hTheta selected.val,
      map_one, Units.val_one]
  have hpair := pairing_eq_finrank (rho.realization.representation.comp N.subtype)
    Uin thetaN hOne
  have hne : characterInnerProduct (thetaN : Uin → ℂ)
      ((rho : G → ℂ) ∘ N.subtype ∘ Uin.subtype) ≠ 0 := by
    change characterInnerProduct _ (fun u : Uin => rho u.val.val) ≠ 0
    change characterInnerProduct _
      (fun u : Uin => rho.realization.character u.val.val) = _ at hpair
    rw [Irr.realization_character] at hpair
    rw [hpair]
    exact_mod_cast (Nat.ne_of_gt hposN)
  obtain ⟨xi, hxi, htheta⟩ := exists_supported_constituent N.subtype Uin.subtype
    rho thetaN hne
  obtain ⟨g, hgxi⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho xi chi hxi hchi
  refine ⟨xi, g, hxi, htheta, hgxi, ?_⟩
  exact positive_after_automorphism (MulAut.conjNormal g) xi chi Uin thetaN
    hOne htheta hgxi

end Feit.OddDOriginalY1SelectedGivenPairR66
