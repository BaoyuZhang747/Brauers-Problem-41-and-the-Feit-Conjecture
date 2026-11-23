import Feit.OddDOriginalDistinctTaylorProjectorR59
import Feit.OddDOriginalProjectorLineR59
import Feit.OddDOriginalSubgroupProjectorTransportR65
import Feit.IsotypicConstituentProjectorR4

/-! The original equal-cuspidal y=0 line application at an actual positive pair.
The all-regular-class Taylor total is derived from the same raw inputs below.
N is the actual subgroup, U c lies in N, and theta is pulled back along that
literal inclusion. The prescribed chi is retained through its LiesAbove map.
Positivity is the original incidence premise; existence of such a pair for
every chi, packet covariance, fields and the final cover are separate.
The same s>=2,t<=s,tau=0 and formal-GM/TCM/J18-J19-ECT5 interpretations remain.
No total, line dimension, constituent uniqueness or field outcome is assumed. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators Classical
open Polynomial
namespace Feit.OddDOriginalY0ProjectorLineR65

open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65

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
/-- The GIVEN positive constituent has a line and is the only positive
restriction constituent at this actual pair. -/
theorem original_y0_projector_line_of_positive (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) (hUN : ∀ c, U c ≤ N) (c : O) (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (hpositive : 0 < Module.finrank ℂ (space chi.realization.representation
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c)))) :
    Module.finrank ℂ (space chi.realization.representation
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) = 1 ∧
    ∀ psi : Irr N, Irr.LiesAbove N.subtype psi rho →
      0 < Module.finrank ℂ (space psi.realization.representation
        ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) →
      psi = chi := by
  have htotal := OddDOriginalDistinctTaylorProjectorR59.y0_global_projector_total
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan
  letI : Representation.IsIrreducible chi.realization.representation :=
    chi.realization.irreducible
  obtain ⟨f, hf⟩ := (Irr.liesAbove_iff_nonzero_intertwiner N.subtype chi rho).mp hchi
  have hfinj : Function.Injective f :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hdim : Module.finrank ℂ (space chi.realization.representation
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) ≤
      Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
        ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (IsotypicConstituentProjectorR4.rangeMap chi.realization.representation
        (rho.realization.representation.comp N.subtype) ((U c).subgroupOf N)
        (thetaInSubgroup N (U c) (hUN c) (theta c)) f).toLinearMap)
      (IsotypicConstituentProjectorR4.rangeMap_injective chi.realization.representation
        (rho.realization.representation.comp N.subtype) ((U c).subgroupOf N)
        (thetaInSubgroup N (U c) (hUN c) (theta c)) f hfinj)
  have htransport := finrank_space_eq rho.realization.representation
    N (U c) (hUN c) (theta c)
  have hupper : Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) ≤ 1 := by
    rw [← htotal]
    exact Finset.single_le_sum
      (f := fun d : O => Module.finrank ℂ
        (space rho.realization.representation (U d) (theta d)))
      (fun d _ => Nat.zero_le _) (Finset.mem_univ c)
  have hline : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) = 1 := by
    rw [htransport] at hdim ⊢
    omega
  obtain ⟨xi, _, hxi, huniq⟩ := OddDOriginalProjectorLineR59.exists_unique_projector_line
    N.subtype rho ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c)) hline
  have hchixi : chi = xi := huniq chi hchi hpositive
  constructor
  · rw [hchixi]
    exact hxi
  · intro psi hpsi hpos
    exact (huniq psi hpsi hpos).trans hchixi.symm

end Feit.OddDOriginalY0ProjectorLineR65
