import Feit.SourcePacketIncidenceFieldsR13
import Feit.IndexedPacketSelectorR13
import Feit.OrdinaryIntersectionPacketCovarianceR6

/-! The matched-pair clause of cla:packet-incidence, on the original lower
parabolic and its literal inflated Levi character. The incidence permutation
and field equality are derived by the source-specific parents. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SourcePacketIncidenceMatchedR13
open ParabolicLeviProjectionR13 ParabolicLeviIntersectionR13
open OrdinaryInductionPacketTotalR6 SelectorStabilizerGeometryR2
open SourcePacketIncidencePermutationR13

variable {G : Type} [Group G] [Fintype G]
  (P L U N : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (hUN : U ≤ N)
  (r : ℕ) (beta : Fin r → Irr (N.subgroupOf L))

def inflated (j : Fin r) : Irr (P.subgroupOf N) :=
  OrdinaryIntersectionPacketCovarianceR6.inflatedCharacter P N (N.subgroupOf L)
    (lowerProjection P L U hLP hUP hdis hfactor N hUN)
    (lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN) (beta j)

theorem inflated_apply (j : Fin r) (p : P.subgroupOf N) :
    inflated P L U N hLP hUP hdis hfactor hUN r beta j p =
      beta j (lowerProjection P L U hLP hUP hdis hfactor N hUN
        (intersectionEquiv P N p)) :=
  (VirtualFiberProduct.pullbackIrr_apply _ _ p).trans
    (OrdinarySurjectiveInflationR6.inflate_apply _ _ _ _)

theorem inflated_field (j : Fin r) :
    (inflated P L U N hLP hUP hdis hfactor hUN r beta j).field = (beta j).field := by
  change characterField (inflated P L U N hLP hUP hdis hfactor hUN r beta j :
    P.subgroupOf N → ℂ) = characterField (beta j : N.subgroupOf L → ℂ)
  have he : (inflated P L U N hLP hUP hdis hfactor hUN r beta j :
      P.subgroupOf N → ℂ) =
      (beta j : N.subgroupOf L → ℂ) ∘
        (fun p => lowerProjection P L U hLP hUP hdis hfactor N hUN
          (intersectionEquiv P N p)) :=
    funext (inflated_apply P L U N hLP hUP hdis hfactor hUN r beta j)
  rw [he]
  exact characterField_comp_eq_of_surjective _ _
    ((lowerProjection_surjective P L U hLP hUP hdis hfactor N hUN).comp
      (intersectionEquiv P N).surjective)

variable [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]
  (rho : Irr G) (psi : Irr L) (chi : Fin r → Irr N)
  (hchi : Function.Injective chi) (hbeta : Function.Injective beta)
  (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
  (hpsi : ∀ l : N.subgroupOf L, psi l.val = ∑ j, beta j l)
  (cover : ∀ g : G, ∃ n : N, ∃ l : L, g = (n : G) * (l : G))
  (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
    (fun g => tau (QuotientGroup.mk' N g) * rho g)
    (inducedCharacterFunction P
      (fun p => psi (projection P L U hLP hUP hdis hfactor p)))) = (r : ℂ))

theorem inflated_indicator (i j : Fin r) :
    characterInnerProduct (chi i : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (inflated P L U N hLP hUP hdis hfactor hUN r beta j : P.subgroupOf N → ℂ)) =
      if permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
        hchi hbeta hrho hpsi cover htotal i = j then 1 else 0 := by
  have he : (inflated P L U N hLP hUP hdis hfactor hUN r beta j :
      P.subgroupOf N → ℂ) =
      fun p => beta j (lowerProjection P L U hLP hUP hdis hfactor N hUN
        (intersectionEquiv P N p)) :=
    funext (inflated_apply P L U N hLP hUP hdis hfactor hUN r beta j)
  rw [he]
  exact SourcePacketIncidencePermutationR13.pairing_eq_indicator
    P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
      hchi hbeta hrho hpsi cover htotal i j

variable (hN : BrauerRealisationInput N) (hD : BrauerRealisationInput (N.subgroupOf L))
  (hsets : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    Irr.galoisConjugate hN sigma '' Set.range chi = Set.range chi ↔
      Irr.galoisConjugate hD sigma '' Set.range beta = Set.range beta)
  [Group.IsPerfect N] (i : Fin r)

local instance realizationNonempty : Nonempty (Fin (chi i).realization.dimension) :=
  ⟨⟨0, (chi i).realization.degree_pos⟩⟩

local instance realizationIrreducible :
    Representation.IsIrreducible (chi i).realization.representation :=
  (chi i).realization.irreducible

include hN hD hsets in
theorem matched_pair
    (hnorm : Subgroup.normalizer (P.subgroupOf N : Set N) = P.subgroupOf N)
    (hproper : P.subgroupOf N < ⊤)
    (hadjust : ∀ a : automorphisms (chi i), ∃ x : N,
      ∃ b : BKNT.subgroupAutomorphisms (P.subgroupOf N),
        b.val = MulAut.conj x * a.val ∧
          Set.MapsTo (Irr.automorphism (restrictionHom (P.subgroupOf N) b))
            (Set.range (inflated P L U N hLP hUP hdis hfactor hUN r beta))
            (Set.range (inflated P L U N hLP hUP hdis hfactor hUN r beta)))
    (hOmega : BrauerRealisationInput
      (SourceSelectorCoverR2.Cover (chi i) (chi i).realization.representation
        (fun n => congrFun (chi i).realization_character n)))
    (hLower : BrauerRealisationInput
      (SourceSelectorCoverR2.lower (chi i) (chi i).realization.representation
        (fun n => congrFun (chi i).realization_character n) (P.subgroupOf N)
        (inflated P L U N hLP hUP hdis hfactor hUN r beta
          (permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
            hchi hbeta hrho hpsi cover htotal i)))) :
    ∃ Q : CyclotomicMatchedPairRealization N (chi i).realization (automorphisms (chi i)),
      ∃ e : P.subgroupOf N ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ p, Q.normalEquiv ⟨(e p).val, (e p).property.1⟩ = p.val) ∧
        (∀ p, Q.pair.alpha.character (e p) =
          beta (permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
            hchi hbeta hrho hpsi cover htotal i)
            (lowerProjection P L U hLP hUP hdis hfactor N hUN (intersectionEquiv P N p))) := by
  have hfield := SourcePacketIncidenceFieldsR13.field_eq P L U N hLP hUP hdis hfactor
    hUN r rho psi chi beta hchi hbeta hrho hpsi cover htotal hN hD hsets i
  let pi := permutation P L U N hLP hUP hdis hfactor hUN r rho psi chi beta
    hchi hbeta hrho hpsi cover htotal
  have hf : (chi i).field ≤
      (inflated P L U N hLP hUP hdis hfactor hUN r beta (pi i)).field := by
    rw [inflated_field]
    exact le_of_eq hfield
  obtain ⟨Q, e, he, hvalue⟩ := IndexedPacketSelectorR13.matched_pair (P.subgroupOf N)
    chi (inflated P L U N hLP hUP hdis hfactor hUN r beta) pi
    (inflated_indicator P L U N hLP hUP hdis hfactor hUN r beta rho psi chi
      hchi hbeta hrho hpsi cover htotal)
    i (chi i).realization.representation (fun n => congrFun (chi i).realization_character n)
    hnorm hproper hf hadjust hOmega hLower
  refine ⟨Q, e, he, ?_⟩
  intro p
  exact (hvalue p).trans (inflated_apply P L U N hLP hUP hdis hfactor hUN r beta (pi i) p)

end Feit.SourcePacketIncidenceMatchedR13
