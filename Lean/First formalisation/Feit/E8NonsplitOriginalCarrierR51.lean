import Feit.E8RankOneOriginalFullActorR48
import Feit.CyclicLiftInvariantExtensionR31
import Feit.OrdinarySurjectiveInflationR6

/-! Transport the SAME original parabolic character onto the literal
normal intersection in S semidirect E. Positive-field invariance gives
full carrier invariance through the retained cyclic-generator theorem.
No chosen extension or full carrier invariance is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalCarrierR51
open CyclicAutomorphismAmbient
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (P : Subgroup S) (hP : P.map phi.toMonoidHom = P)

local notation "N" => normal phi
local notation "H" => carrier phi P 1

include hP in
theorem original_intersection_subgroup :
    (lower phi P).subgroupOf H = (N).subgroupOf H := by
  ext m
  change ((m : Ambient phi) ∈ lower phi P) ↔ ((m : Ambient phi) ∈ N)
  rw [← E8RankOneOriginalFullActorR48.original_intersection phi P hP]
  exact and_iff_left m.property

def parabolicEquiv : P ≃* (N).subgroupOf H :=
  (CyclicLiftRestrictionR15.lowerEquiv phi P 1).trans
    (MulEquiv.subgroupCongr (original_intersection_subgroup phi P hP))

def lowerCharacter (rho : Irr P) : Irr ((N).subgroupOf H) :=
  OrdinarySurjectiveInflationR6.inflate (parabolicEquiv phi P hP).symm.toMonoidHom
    (parabolicEquiv phi P hP).symm.surjective rho

theorem original_lower_values (rho : Irr P) (m : (N).subgroupOf H) :
    lowerCharacter phi P hP rho m = rho ((parabolicEquiv phi P hP).symm m) :=
  OrdinarySurjectiveInflationR6.inflate_apply _ _ rho m

theorem original_lower_field (rho : Irr P) :
    (lowerCharacter phi P hP rho).field = rho.field :=
  OrdinarySurjectiveInflationR6.inflate_field _ _ rho

theorem original_lower_invariance (rho : Irr P)
    (hfield : ∀ p : P, rho (subgroupEquiv phi P P hP p) = rho p)
    (a : H) (m : (N).subgroupOf H) :
    lowerCharacter phi P hP rho (conjugationAction ((N).subgroupOf H) a m) =
      lowerCharacter phi P hP rho m := by
  letI := CyclicLiftQuotientR14.lowerNormal phi P 1 hP (Subgroup.one_mem _)
  let e := MulEquiv.subgroupCongr (original_intersection_subgroup phi P hP)
  have hinv (p : P) : rho.realization.representation.character
      (CyclicLiftInflatedSourceR14.lowerAction phi P 1 hP (Subgroup.one_mem _) p) =
      rho.realization.representation.character p := by
    have he : CyclicLiftInflatedSourceR14.lowerAction phi P 1 hP
        (Subgroup.one_mem _) p = subgroupEquiv phi P P hP p := by
      apply Subtype.ext
      change CyclicLiftSourceTransportR14.action phi (CyclicLiftGeometryR14.lift phi 1) p = phi p
      rw [CyclicLiftSourceTransportR14.action_lift]
      simp only [MulAut.mul_apply, MulAut.conj_apply, one_mul, inv_one, mul_one]
    change rho.realization.character _ = rho.realization.character p
    rw [he, rho.realization_character]
    exact hfield p
  have hcarrier := CyclicLiftInvariantExtensionR31.lower_character_invariant
    phi P 1 hP (Subgroup.one_mem _) (orderOf phi) rfl (map_one phi)
      (by simpa only [one_pow] using P.one_mem)
      rho.realization.representation rho.realization.irreducible hinv
  have hconj : e.symm (conjugationAction ((N).subgroupOf H) a m) =
      conjugationAction ((lower phi P).subgroupOf H) a (e.symm m) := by
    apply Subtype.ext
    rfl
  change rho.realization.character ((CyclicLiftRestrictionR15.lowerEquiv phi P 1).symm
      (e.symm (conjugationAction ((N).subgroupOf H) a m))) =
    rho.realization.character ((CyclicLiftRestrictionR15.lowerEquiv phi P 1).symm (e.symm m))
  rw [hconj]
  exact hcarrier a (e.symm m)

end Feit.E8NonsplitOriginalCarrierR51
