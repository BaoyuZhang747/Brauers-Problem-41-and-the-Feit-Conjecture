import Feit.OrdinaryInductionPacketTotalR6

/-! The total of the actual induction matrix from explicit multiplicity-free
restriction expansions. No cyclic quotient, individual twist coefficient,
matrix total or matching is assumed. The quotient-line total is joined in
a separate finite-abelian argument. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryRestrictionMatrixTotalR12
open OrdinaryInductionPacketTotalR6 OrdinaryMultiplicityMatrixR6

variable {G : Type} [Group G] [Fintype G] (H N : Subgroup G)
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))

include cover

theorem restricted_induced_eq_sum {J : Type*} [Fintype J]
    (psi : Irr H) (beta : J → Irr (N.subgroupOf H))
    (hpsi : ∀ c : N.subgroupOf H, psi c.val = ∑ j, beta j c) :
    (inducedCharacterFunction H (psi : H → ℂ)) ∘ N.subtype =
      fun n => ∑ j, inducedCharacterFunction (H.subgroupOf N)
        (fun c => beta j (intersectionEquiv H N c)) n := by
  letI : Fintype N := Fintype.ofFinite _
  funext n
  have hm := MultiplicityOneMackeyR6.restrict_induced H N cover psi.realization n
  rw [Irr.realization_character] at hm
  change inducedCharacterFunction H (psi : H → ℂ) (n : G) = _
  rw [hm]
  have hf : (fun c : H.subgroupOf N => psi ⟨c.val.val, c.property⟩) =
      fun c => ∑ j, beta j (intersectionEquiv H N c) := by
    funext c
    exact hpsi (intersectionEquiv H N c)
  rw [hf, induced_sum]

theorem total_cast_eq_restricted_pairing {I J : Type*} [Fintype I] [Fintype J]
    (rho : Irr G) (psi : Irr H) (chi : I → Irr N)
    (beta : J → Irr (N.subgroupOf H))
    (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
    (hpsi : ∀ c : N.subgroupOf H, psi c.val = ∑ j, beta j c) :
    ((∑ i, ∑ j, multiplicity (H.subgroupOf N)
      (intersectionEquiv H N).toMonoidHom (chi i) (beta j)) : ℂ) =
      characterInnerProduct ((rho : G → ℂ) ∘ N.subtype)
        ((inducedCharacterFunction H (psi : H → ℂ)) ∘ N.subtype) := by
  letI : Fintype N := Fintype.ofFinite _
  have hr : (rho : G → ℂ) ∘ N.subtype = fun n => ∑ i, chi i n := funext hrho
  rw [hr, restricted_induced_eq_sum H N cover psi beta hpsi, inner_left_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [characterInnerProduct_comm, inner_left_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [characterInnerProduct_comm]
  exact multiplicity_cast (H.subgroupOf N) (intersectionEquiv H N).toMonoidHom
    (chi i) (beta j)

end Feit.OrdinaryRestrictionMatrixTotalR12
