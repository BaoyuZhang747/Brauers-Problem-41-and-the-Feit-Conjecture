import Feit.NormalBaseIntermediateGeometry
import Feit.MackeyConsequences
import Feit.InductionTransport

/-!
# One induced central character for every intermediate ambient group

The character on the original supplement Z is fixed once as Ind_C^Z nu.
The intermediate construction transports that same character through the
literal supplement isomorphism; equality follows from the induction sum.
-/

noncomputable section
namespace Feit.NormalBaseIntermediate

open Feit.NormalBase Feit.NormalInductionCriterion
open scoped BigOperators Classical

variable {G : Type*} [Group G] [Fintype G]
  (V Z J : Subgroup G) [V.Normal] [Z.Normal]
  (hJV : J ≤ V) (hCJ : V ⊓ Z ≤ J)
  (ν : OrdinaryIrreducibleCharacter (V ⊓ Z : Subgroup G))
  (hinertia : ∀ x : G,
    (∀ c : (V ⊓ Z : Subgroup G),
      ν.character (normalConjugation (V ⊓ Z) x c) = ν.character c) → x ∈ V)

def supplementEquiv : supplement Z J ≃* Z :=
  Subgroup.subgroupOfEquivOfLe le_sup_right

/-- The inclusion of the original Z in the actual intermediate ambient JZ. -/
def supplementEmbedding : Z →* ambient Z J := Subgroup.inclusion le_sup_right

/-- Every intermediate induced central character is the same original
Ind_C^Z nu, after the explicit ambient subgroup identification. -/
theorem central_induced_character (z : supplement Z J) :
    letI : (upper Z J).Normal := upper_normal V Z J hJV hCJ
    (MackeyConsequences.intersectionInduced (upper Z J) (supplement Z J)
      (constituent V Z J hJV hCJ ν) (inertia V Z J hJV hCJ ν hinertia)).character z =
    (MackeyConsequences.intersectionInduced V Z ν hinertia).character
      (supplementEquiv Z J z) := by
  let : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  rw [MackeyConsequences.intersectionInduced_character,
    MackeyConsequences.intersectionInduced_character]
  let E := supplementEquiv Z J
  have hmem : ∀ x : supplement Z J,
      E x ∈ V.subgroupOf Z ↔ x ∈ (upper Z J).subgroupOf (supplement Z J) := by
    intro x
    change (((x : ambient Z J) : G) ∈ V) ↔ (((x : ambient Z J) : G) ∈ J)
    exact ⟨fun hx => hCJ ⟨hx, x.property⟩, fun hx => hJV hx⟩
  exact InductionTransport.induced E ((upper Z J).subgroupOf (supplement Z J))
    (V.subgroupOf Z) hmem
    (fun t => ν.character (MackeyConsequences.intersectionEquiv V Z t)) z

include hJV in
/-- The restriction of the actual intermediate induction is homogeneous
over the original, fixed character on Z. -/
theorem induced_restriction_original
    (ξ : OrdinaryIrreducibleCharacter J)
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
    (Ξ : OrdinaryIrreducibleCharacter (ambient Z J))
    (hΞ : Ξ.character = inducedCharacterFunction (upper Z J) (upperCharacter Z J ξ).character)
    (z : Z) :
    Ξ.character (supplementEmbedding Z J z) =
      (ξ.degree : ℂ) * (MackeyConsequences.intersectionInduced V Z ν hinertia).character z := by
  let : (upper Z J).Normal := upper_normal V Z J hJV hCJ
  let ξ' := upperCharacter Z J ξ
  let ν' := constituent V Z J hJV hCJ ν
  let Ξ' := ordinaryInducedOfCentralAbove (upper Z J) (upper Z J ⊓ supplement Z J)
    inf_le_left (centrality V Z J hJV hcentral) ξ' ν'
    (above V Z J hJV hCJ ξ ν hAbove) (inertia V Z J hJV hCJ ν hinertia)
  have hh : Ξ.character = Ξ'.character := hΞ.trans
    (ordinaryInducedOfCentralAbove_character _ _ _ _ _ _ _ _).symm
  have he := MackeyConsequences.central_induced_restriction (upper Z J) (supplement Z J)
    (cover Z J) (centrality V Z J hJV hcentral) ξ' ν'
    (above V Z J hJV hCJ ξ ν hAbove) (inertia V Z J hJV hCJ ν hinertia)
    ((supplementEquiv Z J).symm z)
  rw [central_induced_character V Z J hJV hCJ ν hinertia] at he
  rw [MulEquiv.apply_symm_apply] at he
  rw [hh]
  exact he

/-- Homogeneous restriction along an actual homomorphism gives a genuine
nonzero character pairing, without requiring a subgroup presentation. -/
theorem liesAbove_homogeneous {K L : Type*} [Group K] [Fintype K] [Group L]
    (j : K →* L) (η : OrdinaryIrreducibleCharacter K)
    (Ξ : OrdinaryIrreducibleCharacter L) (d : ℕ) (hd : 0 < d)
    (h : ∀ k, Ξ.character (j k) = (d : ℂ) * η.character k) :
    Irr.LiesAbove j (Irr.ofOrdinary η) (Irr.ofOrdinary Ξ) := by
  change characterInnerProduct η.character (Ξ.character ∘ j) ≠ 0
  have hfun : Ξ.character ∘ j = fun k => (d : ℂ) * η.character k := funext h
  rw [hfun]
  have hself : characterInnerProduct η.character η.character = 1 := by
    let : Fintype K := Fintype.ofFinite K
    let : Invertible (Nat.card K : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    let : Representation.IsIrreducible η.representation := η.irreducible
    have hi := Representation.char_orthonormal η.representation η.representation
    change characterInnerProduct η.character η.character = _ at hi
    rw [← Feit.character_eq_iff_nonempty_representationEquiv η.representation η.representation,
      if_pos rfl] at hi
    exact hi
  have hscale : characterInnerProduct η.character (fun k => (d : ℂ) * η.character k) =
      (d : ℂ) * characterInnerProduct η.character η.character := by
    unfold characterInnerProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hscale, hself, mul_one]
  exact Nat.cast_ne_zero.mpr hd.ne'

include hJV in
/-- The intermediate induced character lies above the same original eta
for every J, rather than an existentially chosen eta depending on J. -/
theorem induced_liesAbove_original
    (ξ : OrdinaryIrreducibleCharacter J)
    (hcentral : ∀ x : (V ⊓ Z : Subgroup G),
      Subgroup.inclusion inf_le_left x ∈ Subgroup.center V)
    (hAbove : ∃ f : Representation.IntertwiningMap ν.representation
      (ξ.representation.comp (Subgroup.inclusion hCJ)), f ≠ 0)
    (Ξ : OrdinaryIrreducibleCharacter (ambient Z J))
    (hΞ : Ξ.character = inducedCharacterFunction (upper Z J) (upperCharacter Z J ξ).character) :
    Irr.LiesAbove (supplementEmbedding Z J)
      (Irr.ofOrdinary (MackeyConsequences.intersectionInduced V Z ν hinertia)) (Irr.ofOrdinary Ξ) :=
  liesAbove_homogeneous _ _ _ ξ.degree ξ.degree_pos
    (induced_restriction_original V Z J hJV hCJ ν hinertia ξ hcentral hAbove Ξ hΞ)

end Feit.NormalBaseIntermediate
