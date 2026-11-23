import Feit.OrdinaryParabolicIndexedMatchingR13
import Feit.ParabolicLeviIntersectionR13

/-! The permutation conclusion of cla:packet-incidence for the original
parabolic radical decomposition. Both projection maps and the lower LU
factorization are derived from that decomposition. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SourcePacketIncidencePermutationR13
open ParabolicLeviProjectionR13 ParabolicLeviIntersectionR13
open OrdinaryInductionPacketTotalR6

variable {G : Type} [Group G] [Fintype G]
  (P L U N : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (hUN : U ≤ N)

include hLP hUP hdis hfactor in
theorem projection_surjective :
    Function.Surjective (projection P L U hLP hUP hdis hfactor) := by
  intro l
  exact ⟨Subgroup.inclusion hLP l, projection_levi P L U hLP hUP hdis hfactor l⟩

include hfactor hUN in
theorem lower_factorization (p : P.subgroupOf N) :
    ∃ l : L.subgroupOf N, ∃ u : U.subgroupOf N, (p : N) = l * u := by
  obtain ⟨l, u, hlu⟩ := hfactor ⟨p.val.val, p.property⟩
  have hl : (l : G) ∈ N := by
    have he : (l : G) = p.val.val * (u : G)⁻¹ := by rw [hlu, mul_inv_cancel_right]
    rw [he]
    exact N.mul_mem p.val.property (N.inv_mem (hUN u.property))
  refine ⟨⟨⟨l.val, hl⟩, l.property⟩,
    ⟨⟨u.val, hUN u.property⟩, u.property⟩, ?_⟩
  exact Subtype.ext hlu

variable [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]
  (r : ℕ) (rho : Irr G) (psi : Irr L)
  (chi : Fin r → Irr N) (beta : Fin r → Irr (N.subgroupOf L))
  (hchi : Function.Injective chi) (hbeta : Function.Injective beta)
  (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
  (hpsi : ∀ l : N.subgroupOf L, psi l.val = ∑ j, beta j l)
  (cover : ∀ g : G, ∃ n : N, ∃ l : L, g = (n : G) * (l : G))
  (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
    (fun g => tau (QuotientGroup.mk' N g) * rho g)
    (inducedCharacterFunction P
      (fun p => psi (projection P L U hLP hUP hdis hfactor p)))) = (r : ℂ))

def permutation : Equiv.Perm (Fin r) :=
  OrdinaryParabolicIndexedMatchingR13.matching P N (N.subgroupOf L)
    (projection P L U hLP hUP hdis hfactor)
    (projection_surjective P L U hLP hUP hdis hfactor)
    (lowerProjection P L U hLP hUP hdis hfactor N hUN)
    (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN)
    (fun _ => rfl) rho psi chi beta hchi hbeta hrho hpsi rfl
    (fun g => by
      obtain ⟨n, l, he⟩ := cover g
      exact ⟨n, Subgroup.inclusion hLP l, he⟩)
    (by simpa only [Fintype.card_fin] using htotal)

theorem pairing_eq_indicator (i j : Fin r) :
    characterInnerProduct (chi i : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (fun p => beta j (lowerProjection P L U hLP hUP hdis hfactor N hUN
          (intersectionEquiv P N p)))) =
      if permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
        hchi hbeta hrho hpsi cover htotal i = j then 1 else 0 := by
  have h := OrdinaryParabolicIndexedMatchingR13.pairing_eq_indicator P N (N.subgroupOf L)
    (projection P L U hLP hUP hdis hfactor)
    (projection_surjective P L U hLP hUP hdis hfactor)
    (lowerProjection P L U hLP hUP hdis hfactor N hUN)
    (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN)
    (fun _ => rfl) rho psi chi beta hchi hbeta hrho hpsi rfl
    (fun g => by
      obtain ⟨n, l, he⟩ := cover g
      exact ⟨n, Subgroup.inclusion hLP l, he⟩)
    (by simpa only [Fintype.card_fin] using htotal) i j
  by_cases he : permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal i = j
  · have he' : OrdinaryParabolicIndexedMatchingR13.matching P N (N.subgroupOf L)
          (projection P L U hLP hUP hdis hfactor)
          (projection_surjective P L U hLP hUP hdis hfactor)
          (lowerProjection P L U hLP hUP hdis hfactor N hUN)
          (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN)
          (fun _ => rfl) rho psi chi beta hchi hbeta hrho hpsi rfl
          (fun g => by
            obtain ⟨n, l, he⟩ := cover g
            exact ⟨n, Subgroup.inclusion hLP l, he⟩)
          (by simpa only [Fintype.card_fin] using htotal) i = j := by
      simpa only [permutation] using he
    rw [if_pos he]
    simpa only [if_pos he'] using h
  · have he' : OrdinaryParabolicIndexedMatchingR13.matching P N (N.subgroupOf L)
          (projection P L U hLP hUP hdis hfactor)
          (projection_surjective P L U hLP hUP hdis hfactor)
          (lowerProjection P L U hLP hUP hdis hfactor N hUN)
          (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN)
          (fun _ => rfl) rho psi chi beta hchi hbeta hrho hpsi rfl
          (fun g => by
            obtain ⟨n, l, he⟩ := cover g
            exact ⟨n, Subgroup.inclusion hLP l, he⟩)
          (by simpa only [Fintype.card_fin] using htotal) i ≠ j := by
      simpa only [permutation] using he
    rw [if_neg he]
    simpa only [if_neg he'] using h

include hchi hbeta hrho hpsi cover htotal in
theorem exists_permutation :
    ∃ pi : Equiv.Perm (Fin r), ∀ i j,
      characterInnerProduct (chi i : N → ℂ)
        (inducedCharacterFunction (P.subgroupOf N)
          (fun p => beta j (lowerProjection P L U hLP hUP hdis hfactor N hUN
            (intersectionEquiv P N p)))) = if pi i = j then 1 else 0 :=
  ⟨permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal,
    pairing_eq_indicator P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal⟩

end Feit.SourcePacketIncidencePermutationR13
