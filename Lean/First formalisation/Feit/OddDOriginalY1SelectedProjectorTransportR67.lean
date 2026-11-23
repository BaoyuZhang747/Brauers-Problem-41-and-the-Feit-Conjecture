import Feit.OddDOriginalY1SelectedGivenPairR66
import Feit.OrdinarySelectorCoordinateTraceR6

/-! Full-projector transport for the SAME selected y1 class and GIVEN character.
The existing producer selects c, xi and g once. The new conclusion transports
its entire projector representation along that literal conjugated pair, including
the lower-group coordinates and dimension. No multiplicity-one, irreducibility,
trace equality, dimension or newly selected witness is an input. The original
A/B/C geometry and later field/actor/cover applications remain separate. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY1SelectedProjectorTransportR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open SourceSelectorCoverR2 OrdinarySelectorCoordinateTransportR6
open OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

local instance {N : Type} [Group N] [Finite N] (U : Subgroup N) : Fintype U :=
  Fintype.ofFinite U

private theorem full_projector_formula {N : Type} [Group N] [Finite N]
    (xi : Irr N) (U : Subgroup N) (theta : Irr U) (m : originalLower U theta) :
    (betaRepresentation xi.realization.representation U theta).character m =
      theta 1 / (Nat.card U : ℂ) * ∑ u : U, theta u⁻¹ * xi (m.val * u.val) := by
  have hy := congrArg Subtype.val ((stabilizerEquivOriginal U theta).apply_symm_apply m)
  change inclusion U theta ((stabilizerEquivOriginal U theta).symm m) = m.val at hy
  change (IsotypicStabilizerTraceR2.representation xi.realization.representation U theta).character
    ((stabilizerEquivOriginal U theta).symm m) = _
  rw [IsotypicStabilizerTraceR2.character_formula, hy]
  have hxi : xi.realization.representation.character = (xi : N → ℂ) := xi.realization_character
  rw [hxi]

private theorem same_conjugator_full_trace {N : Type} [Group N] [Finite N]
    (a : MulAut N) (xi chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hchi : Irr.automorphism a xi = chi) (m : originalLower U theta) :
    (betaRepresentation xi.realization.representation U theta).character m =
      (betaRepresentation chi.realization.representation (upper a U) (eta a U theta)).character
        (lowerEquiv a U theta m) := by
  rw [full_projector_formula, full_projector_formula]
  have hcard : Nat.card U = Nat.card (upper a U) := Nat.card_congr (upperEquiv a U).toEquiv
  have htheta : eta a U theta 1 = theta 1 := by
    simpa only [map_one] using eta_original a U theta (1 : U)
  rw [hcard, htheta]
  congr 1
  apply Fintype.sum_equiv (upperEquiv a U).toEquiv
  intro u
  change theta u⁻¹ * xi (m.val * u.val) =
    eta a U theta ((upperEquiv a U u)⁻¹) *
      chi ((lowerEquiv a U theta m).val * (upperEquiv a U u).val)
  rw [← (upperEquiv a U).map_inv, eta_original]
  have hv (n : N) : chi (a n) = xi n := by
    rw [← hchi, Irr.automorphism_apply]
    change xi (a.symm (a n)) = xi n
    rw [a.symm_apply_apply]
  change theta u⁻¹ * xi (m.val * u.val) = theta u⁻¹ * chi (a m.val * a u.val)
  rw [← map_mul, hv]

private theorem literal_full_projector_transport {N : Type} [Group N] [Finite N]
    (a : MulAut N) (xi chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hchi : Irr.automorphism a xi = chi) :
    ∃ eM : originalLower U theta ≃*
        originalLower (U.map a.toMonoidHom)
          (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta),
      (∀ m, (eM m).val = a m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation U theta).character m =
        (betaRepresentation chi.realization.representation (U.map a.toMonoidHom)
          (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)).character (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation U theta) =
        Module.finrank ℂ (space chi.realization.representation (U.map a.toMonoidHom)
          (VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta)) := by
  have he : upperEquiv a U = a.subgroupMap U := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    rfl
  have heta : eta a U theta = VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta := by
    rw [OrdinarySelectorCoordinateTransportR6.eta, he]
    rfl
  have htr := same_conjugator_full_trace a xi chi U theta hchi
  have hdim : Module.finrank ℂ (space xi.realization.representation U theta) =
      Module.finrank ℂ (space chi.realization.representation (upper a U) (eta a U theta)) := by
    have hh := htr (1 : originalLower U theta)
    rw [map_one, Representation.char_one, Representation.char_one] at hh
    exact_mod_cast hh
  have hall : ∃ eM : originalLower U theta ≃* originalLower (upper a U) (eta a U theta),
      (∀ m, (eM m).val = a m.val) ∧
      (∀ m, (betaRepresentation xi.realization.representation U theta).character m =
        (betaRepresentation chi.realization.representation (upper a U) (eta a U theta)).character
          (eM m)) ∧
      Module.finrank ℂ (space xi.realization.representation U theta) =
        Module.finrank ℂ (space chi.realization.representation (upper a U) (eta a U theta)) := by
    exact ⟨lowerEquiv a U theta, fun _ => rfl, htr, hdim⟩
  rw [heta] at hall
  exact hall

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
/-- The same selected c/xi/g with its literal full-projector transport. -/
theorem original_y1_same_selected_full_projector_transport (hs : 2 ≤ s)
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
          (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal g).subgroupMap Uin).symm thetaN)) := by
  obtain ⟨xi, g, hxi, htheta, hgxi, hpos⟩ :=
    OddDOriginalY1SelectedGivenPairR66.original_y1_same_selected_given_pair
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
  refine ⟨xi, g, hxi, htheta, hgxi, hpos, ?_⟩
  exact literal_full_projector_transport (MulAut.conjNormal g) xi chi _ _ hgxi

end Feit.OddDOriginalY1SelectedProjectorTransportR67
