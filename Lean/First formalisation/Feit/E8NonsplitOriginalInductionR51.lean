import Feit.E8NonsplitOriginalCarrierR51
import Feit.InductionTransport

/-! Literal transport of the original parabolic induction to the normal
subgroup of the same positive-field semidirect product. The original
Harish--Chandra two-constituent equation remains an equation on S; its
normal-intersection version is derived, not supplied separately. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonsplitOriginalInductionR51
open CyclicAutomorphismAmbient E8NonsplitOriginalCarrierR51
open MultiplicityOneTheoremR6

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (P : Subgroup S) (hP : P.map phi.toMonoidHom = P)

local notation "N" => normal phi
local notation "H" => CyclicLiftQuotientR14.carrier phi P 1

include hP in
theorem original_normal_membership (s : S) :
    normalEquiv phi s ∈ (H).subgroupOf N ↔ s ∈ P := by
  constructor
  · intro hs
    have hl : (SemidirectProduct.inl s : Ambient phi) ∈
        CyclicLiftGeometryR14.lower phi P := by
      rw [← E8RankOneOriginalFullActorR48.original_intersection phi P hP]
      exact ⟨(normalEquiv phi s).property, hs⟩
    obtain ⟨t, ht, he⟩ := hl
    have hts : t = s := congrArg (fun a : Ambient phi => a.left) he
    exact hts ▸ ht
  · intro hs
    exact Subgroup.mem_sup_left ⟨s, hs, rfl⟩

def upperCharacter (chi : Irr S) : Irr N :=
  OrdinarySurjectiveInflationR6.inflate (normalEquiv phi).symm.toMonoidHom
    (normalEquiv phi).symm.surjective chi

theorem original_upper_values (chi : Irr S) (n : N) :
    upperCharacter phi chi n = chi ((normalEquiv phi).symm n) :=
  OrdinarySurjectiveInflationR6.inflate_apply _ _ chi n

theorem original_upper_degree (chi : Irr S) :
    (upperCharacter phi chi).degree = chi.degree := by
  have h := original_upper_values phi chi 1
  rw [Irr.apply_one, map_one, Irr.apply_one] at h
  exact_mod_cast h

theorem original_induced_trace (rho : Irr P) (s : S) :
    inducedCharacterFunction ((H).subgroupOf N)
      (intersectionCharacter N H (lowerCharacter phi P hP rho)) (normalEquiv phi s) =
      inducedCharacterFunction P (rho : P → ℂ) s := by
  let F := intersectionCharacter N H (lowerCharacter phi P hP rho)
  have ht := InductionTransport.induced (normalEquiv phi) P ((H).subgroupOf N)
    (original_normal_membership phi P hP) F s
  have hf : (fun p : P => F (InductionTransport.subgroupEquiv (normalEquiv phi)
      P ((H).subgroupOf N) (original_normal_membership phi P hP) p)) =
      (rho : P → ℂ) := by
    funext p
    change lowerCharacter phi P hP rho _ = rho p
    rw [original_lower_values]
    apply congrArg (fun x : P => rho x)
    apply (parabolicEquiv phi P hP).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    rfl
  rw [hf] at ht
  exact ht.symm

theorem original_two_constituents (rho : Irr P) (chi0 chi1 : Irr S)
    (hInd : inducedCharacterFunction P (rho : P → ℂ) = fun s => chi0 s + chi1 s) :
    inducedCharacterFunction ((H).subgroupOf N)
      (intersectionCharacter N H (lowerCharacter phi P hP rho)) =
      fun n => upperCharacter phi chi0 n + upperCharacter phi chi1 n := by
  funext n
  obtain ⟨s, rfl⟩ := (normalEquiv phi).surjective n
  rw [original_induced_trace phi P hP, hInd, original_upper_values,
    original_upper_values, MulEquiv.symm_apply_apply]

end Feit.E8NonsplitOriginalInductionR51
