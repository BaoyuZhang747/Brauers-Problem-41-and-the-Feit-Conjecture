import Feit.OrdinaryInflationPacketsR6
import Feit.OrdinaryTwistDeterminant
import Feit.VirtualFiberProductTransport

/-! Actual restriction packets are preserved when an ambient character is
carried to a line twist trivial on the subgroup. Literal projection naturality
then preserves the same inflated packet. No constituent fixedness or packet
preservation is an input; the ambient character covariance remains explicit. -/

noncomputable section
namespace Feit.OrdinaryPacketAutomorphismR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6

variable {H G : Type} [Group H] [Group G]

theorem inverse_square (f : H →* G) (a : MulAut H) (b : MulAut G)
    (hsquare : ∀ h, f (a h) = b (f h)) (h : H) :
    f (a.symm h) = b.symm (f h) := by
  apply b.injective
  rw [MulEquiv.apply_symm_apply, ← hsquare, MulEquiv.apply_symm_apply]

theorem inflate_automorphism (f : H →* G) (hf : Function.Surjective f)
    (a : MulAut H) (b : MulAut G) (hsquare : ∀ h, f (a h) = b (f h))
    (rho : Irr G) :
    Irr.automorphism a (inflate f hf rho) = inflate f hf (Irr.automorphism b rho) := by
  apply Irr.ext
  intro h
  simp only [Irr.automorphism_apply, inflate_apply, inverse_square f a b hsquare]

theorem restriction_pairing_covariance [Finite H] [Finite G]
    (i : H →* G) (a : MulAut H) (b : MulAut G)
    (hsquare : ∀ h, i (a h) = b (i h)) (rho : Irr G) (theta : Irr H) :
    characterInnerProduct (Irr.automorphism a theta : H → ℂ)
      (fun h => Irr.automorphism b rho (i h)) =
      characterInnerProduct (theta : H → ℂ) (fun h => rho (i h)) := by
  rw [show (Irr.automorphism a theta : H → ℂ) =
    (fun h => theta (a.symm h)) from funext (Irr.automorphism_apply a theta)]
  simp only [Irr.automorphism_apply]
  rw [show (fun h => rho (b.symm (i h))) =
      (fun h => rho (i (a.symm h))) from
    funext (fun h => congrArg rho (inverse_square i a b hsquare h).symm)]
  exact VirtualFiberProduct.pairing_comp_equiv a.symm (theta : H → ℂ) (fun h => rho (i h))

theorem liesAbove_of_twist_covariance [Finite H] [Finite G]
    (i : H →* G) (a : MulAut H) (b : MulAut G)
    (hsquare : ∀ h, i (a h) = b (i h)) (rho : Irr G) (theta : Irr H)
    (ell : G →* ℂˣ) (hell : ∀ h, ell (i h) = 1)
    (hcov : Irr.automorphism b rho = rho.twist ell)
    (htheta : Irr.LiesAbove i theta rho) :
    Irr.LiesAbove i (Irr.automorphism a theta) rho := by
  have hp := restriction_pairing_covariance i a b hsquare rho theta
  rw [hcov] at hp
  simp only [Irr.twist_apply, hell, Units.val_one, one_mul] at hp
  change characterInnerProduct (Irr.automorphism a theta : H → ℂ)
    (fun h => rho (i h)) ≠ 0
  rw [hp]
  exact htheta

variable {P L : Type} [Group P] [Group L] [Finite P] [Finite L]
  (f : P →* L) (hf : Function.Surjective f)
  (C : Subgroup P) (D : Subgroup L) [C.Normal] [D.Normal]
  (fC : C →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : C, (fC c : L) = f (c : P))
  (aC : MulAut C) (aD : MulAut D) (aL : MulAut L)
  (hprojection : ∀ c, fC (aC c) = aD (fC c))
  (hrestriction : ∀ d : D, (aD d : L) = aL (d : L))
  (rho : Irr L) (ell : L →* ℂˣ) (hell : ∀ d : D, ell (d : L) = 1)
  (hcov : Irr.automorphism aL rho = rho.twist ell)

def transported (theta : Packet D rho) : Packet D rho :=
  ⟨Irr.automorphism aD theta.val,
    liesAbove_of_twist_covariance D.subtype aD aL hrestriction rho theta.val
      ell hell hcov theta.property⟩

include hprojection in
theorem packetEquiv_covariance (theta : Packet D rho) :
    Irr.automorphism aC
      (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho theta).val =
      (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho
        (transported D aD aL hrestriction rho ell hell hcov theta)).val :=
  inflate_automorphism fC hfC aC aD hprojection theta.val

include hsquare hprojection hrestriction hell hcov in
theorem inflated_packet_preserved (theta : Packet D rho) :
    Irr.LiesAbove C.subtype
      (Irr.automorphism aC (inflate fC hfC theta.val)) (inflate f hf rho) := by
  rw [inflate_automorphism fC hfC aC aD hprojection]
  exact (liesAbove_iff f hf C D fC hfC hsquare rho _).mpr
    (transported D aD aL hrestriction rho ell hell hcov theta).property

include hprojection hrestriction hell hcov in
theorem exists_same_packet (theta : Packet D rho) :
    ∃ beta : Packet D rho, Irr.automorphism aC
      (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho theta).val =
      (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho beta).val :=
  ⟨transported D aD aL hrestriction rho ell hell hcov theta,
    packetEquiv_covariance f hf C D fC hfC hsquare aC aD aL
      hprojection hrestriction rho ell hell hcov theta⟩

end Feit.OrdinaryPacketAutomorphismR6
