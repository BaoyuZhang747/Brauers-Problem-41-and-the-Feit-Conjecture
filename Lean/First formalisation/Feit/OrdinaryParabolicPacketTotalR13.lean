import Feit.OrdinaryAbelianPacketTotalR13
import Feit.OrdinaryInflationPacketsR6

/-! The abelian packet total for literal parabolic induction of an inflated
Levi character. The commuting surjections are explicit structural data;
the lower restriction expansion is derived, not assumed after inflation. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryParabolicPacketTotalR13
open OrdinarySurjectiveInflationR6 OrdinaryInductionPacketTotalR6
open OrdinaryMultiplicityMatrixR6

variable {G L : Type} [Group G] [Fintype G] [Group L] [Finite L]
  (P N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]
  (D : Subgroup L) (f : P →* L) (hf : Function.Surjective f)
  (fC : N.subgroupOf P →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : N.subgroupOf P, (fC c : L) = f (c : P))

include hf hsquare

theorem inflated_restriction_expansion {J : Type*} [Fintype J]
    (psi : Irr L) (beta : J → Irr D)
    (hpsi : ∀ d : D, psi d.val = ∑ j, beta j d)
    (c : N.subgroupOf P) :
    inflate f hf psi (c : P) = ∑ j, inflate fC hfC (beta j) c := by
  simp only [inflate_apply]
  rw [← hsquare c]
  exact hpsi (fC c)

theorem total_eq_card {I J : Type*} [Fintype I] [Fintype J]
    (cover : ∀ g : G, ∃ n : N, ∃ p : P, g = (n : G) * (p : G))
    (rho : Irr G) (psi : Irr L) (chi : I → Irr N) (beta : J → Irr D)
    (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
    (hpsi : ∀ d : D, psi d.val = ∑ j, beta j d)
    (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
      (fun g => tau (QuotientGroup.mk' N g) * rho g)
      (inducedCharacterFunction P (fun p => psi (f p)))) = (Fintype.card I : ℂ)) :
    (∑ i, ∑ j, multiplicity (P.subgroupOf N)
      (intersectionEquiv P N).toMonoidHom (chi i) (inflate fC hfC (beta j))) =
      Fintype.card I := by
  apply OrdinaryAbelianPacketTotalR13.total_eq_card P N cover rho
    (inflate f hf psi) chi (fun j => inflate fC hfC (beta j)) hrho
    (inflated_restriction_expansion P N D f hf fC hfC hsquare psi beta hpsi)
  have he : (inflate f hf psi : P → ℂ) = fun p => psi (f p) :=
    funext (inflate_apply f hf psi)
  rw [he]
  exact htotal

end Feit.OrdinaryParabolicPacketTotalR13
