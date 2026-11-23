import Feit.OrdinaryPacketAutomorphismR6
import Feit.FiniteHeisenbergIsomorphismR3

/-! Restrict actual parabolic and Levi automorphisms, and derive covariance
of the restricted projection and its original inflated packet. -/

noncomputable section
namespace Feit.OrdinaryRestrictedPacketCovarianceR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6
open FiniteHeisenbergIsomorphismR3

variable {P L : Type} [Group P] [Group L]
  (C : Subgroup P) (D : Subgroup L)
  (aP : MulAut P) (aL : MulAut L)
  (hC : ∀ p, aP p ∈ C ↔ p ∈ C) (hD : ∀ l, aL l ∈ D ↔ l ∈ D)

def lowerParabolic : MulAut C := restriction C C aP hC
def lowerLevi : MulAut D := restriction D D aL hD

variable (f : P →* L) (fC : C →* D)
  (hsquare : ∀ c : C, (fC c : L) = f (c : P))
  (hprojection : ∀ p, f (aP p) = aL (f p))

include hsquare hprojection in
theorem lower_projection_square (c : C) :
    fC (lowerParabolic C aP hC c) = lowerLevi D aL hD (fC c) := by
  apply Subtype.ext
  rw [hsquare]
  change f (aP c.val) = aL (fC c).val
  rw [hsquare, hprojection]

variable [Finite P] [Finite L] [C.Normal] [D.Normal]
  (hf : Function.Surjective f) (hfC : Function.Surjective fC)
  (rho : Irr L) (ell : L →* ℂˣ) (hell : ∀ d : D, ell (d : L) = 1)
  (hcov : Irr.automorphism aL rho = rho.twist ell)

include hprojection hD hell hcov in
theorem exists_same_packet (theta : Packet D rho) :
    ∃ beta : Packet D rho,
      Irr.automorphism (lowerParabolic C aP hC)
        (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho theta).val =
        (OrdinaryInflationPacketsR6.packetEquiv f hf C D fC hfC hsquare rho beta).val :=
  OrdinaryPacketAutomorphismR6.exists_same_packet f hf C D fC hfC hsquare
    (lowerParabolic C aP hC) (lowerLevi D aL hD) aL
    (lower_projection_square C D aP aL hC hD f fC hsquare hprojection)
    (fun _ => rfl) rho ell hell hcov theta

include hsquare hprojection hD hell hcov in
theorem inflated_packet_preserved (theta : Packet D rho) :
    Irr.LiesAbove C.subtype
      (Irr.automorphism (lowerParabolic C aP hC) (inflate fC hfC theta.val))
      (inflate f hf rho) :=
  OrdinaryPacketAutomorphismR6.inflated_packet_preserved f hf C D fC hfC hsquare
    (lowerParabolic C aP hC) (lowerLevi D aL hD) aL
    (lower_projection_square C D aP aL hC hD f fC hsquare hprojection)
    (fun _ => rfl) rho ell hell hcov theta

end Feit.OrdinaryRestrictedPacketCovarianceR6
