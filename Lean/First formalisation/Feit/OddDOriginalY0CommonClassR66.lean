import Feit.OddDOriginalY0GivenPairLineR66
import Feit.OddDOriginalTotalWeightsR55
import Feit.IsotypicConstituentProjectorR4

/-! A common actual Taylor class for every original y=0 constituent.
The SAME rho-projector dimensions are monotone under the actual constituent
injection and invariant under the literal G-conjugated subgroup/character.
Total1 singles out one class. Every GIVEN constituent line from the retained
caller therefore lies on a conjugate of this SAME class. This is the shared
class anchor for later actual-pair incidence, not unique N-orbit or free
D-action, field, full-actor or cover. All original dictionaries stay explicit. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0CommonClassR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

/-- An actual nonzero constituent map injects the SAME theta-projector. -/
theorem projector_finrank_le_restriction
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho)
    (U : Subgroup N) (theta : Irr U) :
    Module.finrank ℂ (space chi.realization.representation U theta) ≤
      Module.finrank ℂ (space (rho.realization.representation.comp N.subtype) U theta) := by
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype chi rho).mp hchi
  letI : Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible
  have hinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (IsotypicConstituentProjectorR4.rangeMap chi.realization.representation
      (rho.realization.representation.comp N.subtype) U theta f).toLinearMap)
    (IsotypicConstituentProjectorR4.rangeMap_injective chi.realization.representation
      (rho.realization.representation.comp N.subtype) U theta f hinj)

/-- Restrict rho, then conjugate the literal subgroup and theta by SAME g. -/
theorem rho_projector_conjugate_finrank
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G)
    (U : Subgroup N) (theta : Irr U) (g : G) :
    Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      (U.map (MulAut.conjNormal g).toMonoidHom)
      (conjugatedTheta (MulAut.conjNormal g) U theta)) =
    Module.finrank ℂ (space (rho.realization.representation.comp N.subtype) U theta) := by
  let a : MulAut N := MulAut.conjNormal g
  let e : U ≃* U.map a.toMonoidHom := a.subgroupMap U
  have ht := OddDOriginalTotalWeightsR55.total_character_transport
    N rho U (U.map a.toMonoidHom) theta (conjugatedTheta a U theta)
    g e (MulEquiv.refl PUnit)
    (1 : PUnit →* stabilizer U theta)
    (1 : PUnit →* stabilizer (U.map a.toMonoidHom) (conjugatedTheta a U theta))
    (by intro u; rfl)
    (by
      intro d
      change (1 : N) = a 1
      exact (map_one a).symm)
    (by
      intro u
      change VirtualFiberProduct.pullbackIrr e.symm theta (e u) = theta u
      rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply])
    (1 : PUnit)
  change (representation (rho.realization.representation.comp N.subtype)
      (U.map a.toMonoidHom) (conjugatedTheta a U theta)).character 1 =
    (representation (rho.realization.representation.comp N.subtype) U theta).character 1 at ht
  rw [Representation.char_one, Representation.char_one] at ht
  exact_mod_cast ht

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
/-- One uniquely supported Taylor class works for every actual constituent. -/
theorem original_y0_common_supported_class (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    : ∃ c : O,
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 1 ∧
      (∀ d : O, 0 < Module.finrank ℂ (space rho.realization.representation (U d) (theta d)) ↔ d = c) ∧
      ∀ chi : Irr N, Irr.LiesAbove N.subtype chi rho → ∃ g : G,
        Module.finrank ℂ (space chi.realization.representation
          (((U c).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
          (conjugatedTheta (MulAut.conjNormal g) ((U c).subgroupOf N)
            (thetaInSubgroup N (U c) (hUN c) (theta c)))) = 1 := by
  classical
  have htotal := OddDOriginalDistinctTaylorProjectorR59.y0_global_projector_total
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan
  let dim : O → ℕ := fun d => Module.finrank ℂ
    (space rho.realization.representation (U d) (theta d))
  have htotal' : ∑ d : O, dim d = 1 := htotal
  have hsumpos : 0 < ∑ d : O, dim d := by rw [htotal']; exact Nat.zero_lt_one
  obtain ⟨c, _, hpos⟩ := Finset.sum_pos_iff.mp hsumpos
  have hupper : dim c ≤ 1 := by
    rw [← htotal']
    exact Finset.single_le_sum (f := dim) (fun d _ => Nat.zero_le _) (Finset.mem_univ c)
  have hline : dim c = 1 := by omega
  have hrest : ∑ d ∈ Finset.univ.erase c, dim d = 0 := by
    have he := Finset.sum_erase_add Finset.univ dim (Finset.mem_univ c)
    rw [htotal', hline] at he
    omega
  have hunique (d : O) (hd : 0 < dim d) : d = c := by
    by_contra hdc
    have hle := Finset.single_le_sum (f := dim)
      (fun x _ => Nat.zero_le _) (show d ∈ Finset.univ.erase c from by simp [hdc])
    rw [hrest] at hle
    omega
  refine ⟨c, hline, ?_, ?_⟩
  · intro d
    constructor
    · exact hunique d
    · rintro rfl
      exact hpos
  · intro chi hchi
    obtain ⟨d, g, hd⟩ := original_y0_given_conjugated_pair_line
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN chi hchi
    have hle := projector_finrank_le_restriction N rho chi hchi
      (((U d).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
      (conjugatedTheta (MulAut.conjNormal g) ((U d).subgroupOf N)
        (thetaInSubgroup N (U d) (hUN d) (theta d)))
    rw [hd, rho_projector_conjugate_finrank,
      finrank_space_eq rho.realization.representation N (U d) (hUN d) (theta d)] at hle
    have hdc : d = c := hunique d (by
      change 0 < Module.finrank ℂ (space rho.realization.representation (U d) (theta d))
      omega)
    subst d
    exact ⟨g, hd⟩

end Feit.OddDOriginalY0CommonClassR66
