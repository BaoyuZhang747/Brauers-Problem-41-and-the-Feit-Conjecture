import Feit.SourcePacketIncidenceMatchedR13
import Feit.ArbitrarySelectorMatchedR33

/-! The revised packet-incidence matched-pair conclusion for arbitrary finite N.
The incidence permutation, chosen multiplicity and fields are reused from R13;
the finite cover is the arbitrary-N isotypic construction from R33. The original
parabolic, inflated lower character and full automorphism image are retained. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SourcePacketIncidenceGeneralR52
open SelectorStabilizerGeometryR2

section Indexed
variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (P : Subgroup N) {r : ℕ} (chi : Fin r → Irr N) (eta : Fin r → Irr P)
  (pi : Equiv.Perm (Fin r))
  (hmat : ∀ i j, characterInnerProduct (chi i : N → ℂ)
    (inducedCharacterFunction P (eta j : P → ℂ)) =
      if pi i = j then 1 else 0)
  (i : Fin r) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hchi : ∀ n, R.character n = chi i n)

include hmat in
theorem indexed_matched_pair
    (hnorm : Subgroup.normalizer (P : Set N) = P) (hproper : P < ⊤)
    (hfield : (chi i).field ≤ (eta (pi i)).field)
    (hadjust : ∀ a : automorphisms (chi i), ∃ x : N,
      ∃ b : BKNT.subgroupAutomorphisms P,
        b.val = MulAut.conj x * a.val ∧
          Set.MapsTo (Irr.automorphism (restrictionHom P b))
            (Set.range eta) (Set.range eta))
    (hOmega : BrauerRealisationInput (ArbitrarySelectorCoverR33.Cover (chi i) R hchi))
    (hLower : BrauerRealisationInput
      (ArbitrarySelectorCoverR33.lower (chi i) R hchi P (eta (pi i)))) :
    ∃ Q : CyclotomicMatchedPairRealization N (chi i).realization (automorphisms (chi i)),
      ∃ e : P ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ p, Q.normalEquiv ⟨(e p).val, (e p).property.1⟩ = p.val) ∧
        (∀ p, Q.pair.alpha.character (e p) = eta (pi i) p) := by
  have hmult : characterInnerProduct (eta (pi i) : P → ℂ)
      (R.character ∘ P.subtype) = 1 := by
    have he : R.character ∘ P.subtype = (fun p : P => chi i p.val) :=
      funext (fun p => hchi p.val)
    rw [he]
    exact IndexedPacketSelectorR13.selected_pairing P chi eta pi hmat i
  have hproduct := IndexedPacketSelectorR13.adjusted_full_innerProduct
    P chi eta pi hmat i hadjust
  have hproper' : originalLower P (eta (pi i)) < ⊤ := by
    rw [SelfNormalizingSelectorR6.originalLower_eq P (eta (pi i)) hnorm]
    exact hproper
  have hfield' : (chi i).field ≤
      (SourceSelectorCoverR2.beta R P (eta (pi i)) hmult).field := by
    rw [SelfNormalizingSelectorR6.beta_field_eq P (eta (pi i)) hnorm R hmult]
    exact hfield
  let Q : CyclotomicMatchedPairRealization N (chi i).realization
      (automorphisms (chi i)) := {
    ambient := ArbitrarySelectorCoverR33.Cover (chi i) R hchi
    normal := ArbitrarySelectorCoverR33.normal (chi i) R hchi
    lower := ArbitrarySelectorCoverR33.lower (chi i) R hchi P (eta (pi i))
    normalEquiv := (ArbitrarySelectorCoverR33.normalEquiv (chi i) R hchi).symm
    actionGroup := conjugationImage (ArbitrarySelectorCoverR33.normal (chi i) R hchi)
    pair := ArbitrarySelectorCoverR33.matchedPair (chi i) R hchi P (eta (pi i))
      hmult hproduct hproper' hfield' hOmega hLower
    action_image := ArbitrarySelectorCoverR33.transported_action_image (chi i) R hchi }
  let e0 := ArbitrarySelectorCoverR33.intersectionEquiv (chi i) R hchi P (eta (pi i))
  let e := (SelfNormalizingSelectorR6.originalEquiv P (eta (pi i)) hnorm).symm.trans e0
  refine ⟨Q, e, ?_, ?_⟩
  · intro p
    change (ArbitrarySelectorCoverR33.normalEquiv (chi i) R hchi).symm
      ((ArbitrarySelectorCoverR33.normalEquiv (chi i) R hchi)
        ((SelfNormalizingSelectorR6.originalEquiv P (eta (pi i)) hnorm).symm p).val) = p.val
    rw [MulEquiv.symm_apply_apply]
    rfl
  · intro p
    change (ArbitrarySelectorCoverR33.intersectionCharacter (chi i) R hchi P
      (eta (pi i)) hmult).character (ArbitrarySelectorCoverR33.intersectionEquiv
        (chi i) R hchi P (eta (pi i))
        ((SelfNormalizingSelectorR6.originalEquiv P (eta (pi i)) hnorm).symm p)) = _
    rw [ArbitrarySelectorCoverR33.intersectionCharacter_apply, MulEquiv.symm_apply_apply,
      SelfNormalizingSelectorR6.beta_original P (eta (pi i)) hnorm R hmult,
      MulEquiv.apply_symm_apply]
end Indexed

open ParabolicLeviProjectionR13 ParabolicLeviIntersectionR13
open OrdinaryInductionPacketTotalR6
open SourcePacketIncidencePermutationR13 SourcePacketIncidenceMatchedR13

variable {G : Type} [Group G] [Fintype G]
  (P L U N : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal] (hUN : U ≤ N)
  (r : ℕ) (beta : Fin r → Irr (N.subgroupOf L))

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

variable (hN : BrauerRealisationInput N) (hD : BrauerRealisationInput (N.subgroupOf L))
  (hsets : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    Irr.galoisConjugate hN sigma '' Set.range chi = Set.range chi ↔
      Irr.galoisConjugate hD sigma '' Set.range beta = Set.range beta)
  (i : Fin r)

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
      (ArbitrarySelectorCoverR33.Cover (chi i) (chi i).realization.representation
        (fun n => congrFun (chi i).realization_character n)))
    (hLower : BrauerRealisationInput
      (ArbitrarySelectorCoverR33.lower (chi i) (chi i).realization.representation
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
  obtain ⟨Q, e, he, hvalue⟩ := indexed_matched_pair (P.subgroupOf N)
    chi (inflated P L U N hLP hUP hdis hfactor hUN r beta) pi
    (inflated_indicator P L U N hLP hUP hdis hfactor hUN r beta rho psi chi
      hchi hbeta hrho hpsi cover htotal)
    i (chi i).realization.representation (fun n => congrFun (chi i).realization_character n)
    hnorm hproper hf hadjust hOmega hLower
  refine ⟨Q, e, he, ?_⟩
  intro p
  exact (hvalue p).trans (inflated_apply P L U N hLP hUP hdis hfactor hUN r beta (pi i) p)


end Feit.SourcePacketIncidenceGeneralR52
