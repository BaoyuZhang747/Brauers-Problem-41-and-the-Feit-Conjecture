import Feit.OrdinaryPacketAutomorphismR6
import Feit.OrdinaryInductionPacketTotalR6
import Feit.SelectorStabilizerGeometryR2

/-! The selector packet on the actual intersection P inside N consists of
literal inflations of the original Levi constituents. Projection and ambient
value squares derive packet preservation for the exact restricted automorphism;
individual eta fixedness is not assumed. -/

noncomputable section
namespace Feit.OrdinaryIntersectionPacketCovarianceR6
open OrdinarySurjectiveInflationR6 OrdinaryCyclicPacketSumR6
open OrdinaryInductionPacketTotalR6 OrdinaryPacketAutomorphismR6
open SelectorStabilizerGeometryR2 VirtualFiberProduct

variable {A B : Type} [Group A] [Group B]

theorem pullback_automorphism (e : A ≃* B) (a : MulAut A) (b : MulAut B)
    (hsquare : ∀ x, e (a x) = b (e x)) (theta : Irr B) :
    Irr.automorphism a (pullbackIrr e theta) = pullbackIrr e (Irr.automorphism b theta) := by
  apply Irr.ext
  intro x
  simp only [Irr.automorphism_apply, pullbackIrr_apply]
  exact congrArg theta (inverse_square e.toMonoidHom a b hsquare x)

variable {G L : Type} [Group G] [Group L] [Finite G] [Finite L]
  (P N : Subgroup G) (D : Subgroup L)
  (fC : N.subgroupOf P →* D) (hfC : Function.Surjective fC) (psi : Irr L)

def inflatedCharacter (beta : Irr D) : Irr (P.subgroupOf N) :=
  pullbackIrr (intersectionEquiv P N) (inflate fC hfC beta)

def packetSet : Set (Irr (P.subgroupOf N)) :=
  Set.range (fun beta : Packet D psi => inflatedCharacter P N D fC hfC beta.val)

theorem inflatedCharacter_mem (beta : Packet D psi) :
    inflatedCharacter P N D fC hfC beta.val ∈ packetSet P N D fC hfC psi :=
  ⟨beta, rfl⟩

variable (aU : MulAut (P.subgroupOf N)) (aC : MulAut (N.subgroupOf P))
  (aD : MulAut D) (aL : MulAut L)
  (hintersection : ∀ u, intersectionEquiv P N (aU u) = aC (intersectionEquiv P N u))
  (hprojection : ∀ c, fC (aC c) = aD (fC c))
  (hrestriction : ∀ d : D, (aD d : L) = aL (d : L))
  (ell : L →* ℂˣ) (hell : ∀ d : D, ell (d : L) = 1)
  (hcov : Irr.automorphism aL psi = psi.twist ell)

include hintersection hprojection hrestriction hell hcov in
theorem mem_packetSet (theta : Packet D psi) :
    Irr.automorphism aU (inflatedCharacter P N D fC hfC theta.val) ∈
      packetSet P N D fC hfC psi := by
  refine ⟨⟨Irr.automorphism aD theta.val,
    liesAbove_of_twist_covariance D.subtype aD aL hrestriction psi theta.val
      ell hell hcov theta.property⟩, ?_⟩
  change pullbackIrr (intersectionEquiv P N) (inflate fC hfC (Irr.automorphism aD theta.val)) =
    Irr.automorphism aU (pullbackIrr (intersectionEquiv P N) (inflate fC hfC theta.val))
  rw [pullback_automorphism _ aU aC hintersection,
    inflate_automorphism fC hfC aC aD hprojection]

include hprojection hrestriction hell hcov in
theorem mem_packetSet_restriction
    (b : BKNT.subgroupAutomorphisms (P.subgroupOf N))
    (hvalue : ∀ u : P.subgroupOf N,
      (aC (intersectionEquiv P N u)).val.val = (b.val u.val).val)
    (theta : Packet D psi) :
    Irr.automorphism (restrictionHom (P.subgroupOf N) b)
      (inflatedCharacter P N D fC hfC theta.val) ∈ packetSet P N D fC hfC psi := by
  apply mem_packetSet P N D fC hfC psi (restrictionHom (P.subgroupOf N) b)
    aC aD aL _ hprojection hrestriction ell hell hcov theta
  intro u
  apply Subtype.ext
  apply Subtype.ext
  exact (hvalue u).symm

end Feit.OrdinaryIntersectionPacketCovarianceR6
