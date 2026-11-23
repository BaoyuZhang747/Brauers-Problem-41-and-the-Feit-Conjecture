import Feit.IsotypicStabilizerTraceR2
import Feit.VirtualFiberProductTransport

/-! Original equivariance of the enriched-packet incidence in
odd_d_equal_cusps.tex334-342. Reindex the SAME U/theta projector and then
the literal eta pairing. The actual subgroup identifications, inclusions
and forward character transport are INTERNAL geometry; projected trace
covariance and incidence equivariance are deductions, not inputs.
Forward character transport means chi'(a n)=chi n (inverse pullback).
No new representation theory or action framework is constructed here. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OddDOriginalProjectedTransportR55
open IsotypicStabilizerTraceR2

variable {N B B' : Type} [Group N] [Group B] [Group B']
  [Finite N] [Finite B] [Finite B']

local instance (U : Subgroup N) : Fintype U := Fintype.ofFinite U

variable (U U' : Subgroup N) (theta : Irr U) (theta' : Irr U')
  (a : MulAut N) (eU : U ≃* U') (eB : B ≃* B')
  (j : B →* stabilizer U theta) (j' : B' →* stabilizer U' theta')
  (hU : ∀ u : U, (eU u : N) = a (u : N))
  (hJ : ∀ b : B, inclusion U' theta' (j' (eB b)) = a (inclusion U theta (j b)))
  (htheta : ∀ u : U, theta' (eU u) = theta u)
  (chi chi' : Irr N) (hchi : ∀ n : N, chi' (a n) = chi n)

include hU hJ htheta hchi in
/-- The original geometric transport preserves the actual projected trace,
including its degree/cardinality normalization. -/
theorem projected_character_transport (b : B) :
    Representation.character
      ((representation chi'.realization.representation U' theta').comp j') (eB b) =
    Representation.character
      ((representation chi.realization.representation U theta).comp j) b := by
  change (representation chi'.realization.representation U' theta').character (j' (eB b)) =
    (representation chi.realization.representation U theta).character (j b)
  have hreal (xi : Irr N) : Representation.character xi.realization.representation =
      (xi : N → ℂ) := by
    change xi.realization.character = (xi : N → ℂ)
    exact xi.realization_character
  rw [character_formula, character_formula, hreal chi', hreal chi]
  have hthetaOne : theta' 1 = theta 1 := by
    simpa only [map_one] using htheta 1
  have hcard : Nat.card U = Nat.card U' := Nat.card_congr eU.toEquiv
  rw [hthetaOne, ← hcard]
  congr 1
  symm
  apply Fintype.sum_equiv eU.toEquiv
  intro u
  change theta u⁻¹ * chi (inclusion U theta (j b) * (u : N)) =
    theta' (eU u)⁻¹ * chi' (inclusion U' theta' (j' (eB b)) * (eU u : N))
  rw [← map_inv, htheta, hU, hJ, ← map_mul, hchi]

include hU hJ htheta hchi in
/-- The SAME enriched eta and ordinary constituent have equal projected
incidence multiplicity under the actual forward transport. In particular,
nonzero incidence is equivariant; no covariance premise is supplied. -/
theorem projected_pairing_transport
    (eta : Irr B) (eta' : Irr B')
    (heta : ∀ b : B, eta' (eB b) = eta b) :
    characterInnerProduct (eta' : B' → ℂ)
      (Representation.character
        ((representation chi'.realization.representation U' theta').comp j')) =
    characterInnerProduct (eta : B → ℂ)
      (Representation.character
        ((representation chi.realization.representation U theta).comp j)) := by
  have he : (fun b : B => eta' (eB b)) = (eta : B → ℂ) := funext heta
  have ht : (fun b : B => Representation.character
      ((representation chi'.realization.representation U' theta').comp j') (eB b)) =
      Representation.character
        ((representation chi.realization.representation U theta).comp j) := by
    funext b
    exact projected_character_transport U U' theta theta' a eU eB j j'
      hU hJ htheta chi chi' hchi b
  have hp := VirtualFiberProduct.pairing_comp_equiv eB (eta' : B' → ℂ)
    (Representation.character
      ((representation chi'.realization.representation U' theta').comp j'))
  rw [he, ht] at hp
  exact hp.symm

end Feit.OddDOriginalProjectedTransportR55
