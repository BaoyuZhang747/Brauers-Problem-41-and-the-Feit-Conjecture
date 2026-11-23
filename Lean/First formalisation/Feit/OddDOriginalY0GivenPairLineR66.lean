import Feit.OddDOriginalDistinctTaylorProjectorR59
import Feit.OddDOriginalProjectorLineR59
import Feit.OddDOriginalSubgroupProjectorTransportR65
import Feit.OrdinaryCliffordOrbitR3

/-! A line for the GIVEN y=0 constituent on an actual conjugated pair.
The raw all-class Taylor inputs derive total1. The resulting supported pair
has a constituent xi; the existing ordinary Clifford theorem supplies the
actual g carrying xi to GIVEN chi. Both subgroup and theta are transported
along this SAME conjugation. No positive-pair, line or conjugator outcome is
an input. The result exposes g; it does not assert positivity at the fixed
class representative for chi, unique N-orbit, free D-action, field or cover.
Original y0/tau0, s>=2,t<=s, TCM8/J18-J19-ECT5 and formal-GM domains remain. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0GivenPairLineR66

open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

/-- The prescribed character on the literal image under the same automorphism. -/
def conjugatedTheta {N : Type} [Group N]
    (a : MulAut N) (U : Subgroup N) (theta : Irr U) :
    Irr (U.map a.toMonoidHom) :=
  VirtualFiberProduct.pullbackIrr (a.subgroupMap U).symm theta

private theorem pairing_eq_finrank {N : Type} [Group N] [Finite N]
    (chi : Irr N) (U : Subgroup N) (theta : Irr U) (hOne : theta 1 = 1) :
    characterInnerProduct (theta : U → ℂ) (fun u : U => chi u.val) =
      (Module.finrank ℂ (space chi.realization.representation U theta) : ℂ) := by
  letI : Fintype U := Fintype.ofFinite U
  have ht := character_formula chi.realization.representation U theta 1
  have hchar : chi.realization.representation.character = (chi : N → ℂ) :=
    chi.realization_character
  have ht' : (Module.finrank ℂ (space chi.realization.representation U theta) : ℂ) =
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, theta u⁻¹ * chi (u : N) := by
    simpa only [Representation.char_one, map_one, one_mul, hOne, one_div, hchar]
      using ht
  simpa only [characterInnerProduct, mul_comm] using ht'.symm

private theorem line_after_automorphism {N : Type} [Group N] [Finite N]
    (a : MulAut N) (xi chi : Irr N) (U : Subgroup N) (theta : Irr U)
    (hOne : theta 1 = 1)
    (hline : Module.finrank ℂ (space xi.realization.representation U theta) = 1)
    (hchi : Irr.automorphism a xi = chi) :
    Module.finrank ℂ (space chi.realization.representation
      (U.map a.toMonoidHom) (conjugatedTheta a U theta)) = 1 := by
  let e : U ≃* U.map a.toMonoidHom := a.subgroupMap U
  have hp := VirtualFiberProduct.pairing_comp_equiv e
    (conjugatedTheta a U theta : U.map a.toMonoidHom → ℂ)
    (fun u : U.map a.toMonoidHom => chi u.val)
  have htheta : (fun u : U => conjugatedTheta a U theta (e u)) =
      (theta : U → ℂ) := by
    funext u
    change (VirtualFiberProduct.pullbackIrr e.symm theta) (e u) = theta u
    rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply]
  have hchar : (fun u : U => chi (e u).val) = (fun u : U => xi u.val) := by
    funext u
    rw [← hchi, Irr.automorphism_apply]
    change xi (a.symm (a u.val)) = xi u.val
    rw [a.symm_apply_apply]
  rw [htheta, hchar] at hp
  have hmult : characterInnerProduct
      (conjugatedTheta a U theta : U.map a.toMonoidHom → ℂ)
      (fun u : U.map a.toMonoidHom => chi u.val) = 1 := by
    rw [← hp, pairing_eq_finrank xi U theta hOne, hline, Nat.cast_one]
  have hOne' : conjugatedTheta a U theta 1 = 1 := by
    change (VirtualFiberProduct.pullbackIrr e.symm theta) 1 = 1
    rw [VirtualFiberProduct.pullbackIrr_apply, map_one, hOne]
  have hdim : (Module.finrank ℂ (space chi.realization.representation
      (U.map a.toMonoidHom) (conjugatedTheta a U theta)) : ℂ) = 1 := by
    rw [← pairing_eq_finrank chi (U.map a.toMonoidHom)
      (conjugatedTheta a U theta) hOne', hmult]
  exact_mod_cast hdim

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
/-- Derive a line for the GIVEN constituent at an explicitly conjugated
original pair. Positivity, total1 and a conjugator are not hypotheses. -/
theorem original_y0_given_conjugated_pair_line (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
    ∃ c : O, ∃ g : G,
      Module.finrank ℂ (space chi.realization.representation
        (((U c).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal g) ((U c).subgroupOf N)
          (thetaInSubgroup N (U c) (hUN c) (theta c)))) = 1 := by
  have htotal := OddDOriginalDistinctTaylorProjectorR59.y0_global_projector_total
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan
  have hsumpos : 0 < ∑ c : O,
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) := by
    rw [htotal]
    exact Nat.zero_lt_one
  obtain ⟨c, _, hpos⟩ := Finset.sum_pos_iff.mp hsumpos
  have hupper : Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) ≤ 1 := by
    rw [← htotal]
    exact Finset.single_le_sum
      (f := fun d : O => Module.finrank ℂ (space rho.realization.representation (U d) (theta d)))
      (fun d _ => Nat.zero_le _) (Finset.mem_univ c)
  have hlineG : Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 1 := by
    omega
  have hlineN : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) = 1 :=
    (finrank_space_eq rho.realization.representation N (U c) (hUN c) (theta c)).trans hlineG
  obtain ⟨xi, hxi, hlineXi, _⟩ := OddDOriginalProjectorLineR59.exists_unique_projector_line
    N.subtype rho ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c)) hlineN
  obtain ⟨g, hgxi⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho xi chi hxi hchi
  have hOne : thetaInSubgroup N (U c) (hUN c) (theta c) 1 = 1 := by
    change (VirtualFiberProduct.pullbackIrr (Subgroup.subgroupOfEquivOfLe (hUN c))
      (theta c)) 1 = 1
    rw [VirtualFiberProduct.pullbackIrr_apply, map_one, hTheta c, map_one, Units.val_one]
  refine ⟨c, g, ?_⟩
  exact line_after_automorphism (MulAut.conjNormal g) xi chi ((U c).subgroupOf N)
    (thetaInSubgroup N (U c) (hUN c) (theta c)) hOne hlineXi hgxi

end Feit.OddDOriginalY0GivenPairLineR66
