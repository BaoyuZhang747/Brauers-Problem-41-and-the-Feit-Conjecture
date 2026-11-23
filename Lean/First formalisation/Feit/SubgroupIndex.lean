import Mathlib.GroupTheory.Index

/-!
# The subgroup-index step in the compositum argument

The corrected manuscript's `red:compositum` uses `J = N (J ∩ U)` to obtain
`|J : J ∩ U| = |N : N ∩ U|`, and strict inequality when `N ∩ U < N`.
This file proves exactly that group-theoretic step using actual coset quotient
cardinalities. Neither subgroup is assumed normal. It makes no claim about the
remaining projective representations, character bijections, or field equality.
-/

universe u v

namespace Feit

/-- If every element is a product of an image element and an element of `H`,
the induced map on left-coset quotients is a bijection. Thus the preimage has
the same index as `H`; surjectivity of the homomorphism itself is unnecessary.
This also holds for infinite index, where mathlib's natural index is zero. -/
theorem index_comap_eq_of_factor
    {A : Type u} {B : Type v} [Group A] [Group B]
    (f : A →* B) (H : Subgroup B)
    (factor : ∀ b : B, ∃ a : A, ∃ h : H, b = f a * (h : B)) :
    (H.comap f).index = H.index := by
  have key : ∀ a b : A,
      QuotientGroup.leftRel (H.comap f) a b ↔
        QuotientGroup.leftRel H (f a) (f b) := by
    simp only [QuotientGroup.leftRel_apply]
    intro a b
    exact iff_of_eq (congrArg (· ∈ H) (by rw [f.map_mul, f.map_inv]))
  refine Nat.card_congr
    (Equiv.ofBijective (Quotient.map' f fun a b => (key a b).mp) ⟨?_, ?_⟩)
  · simp_rw [← Quotient.eq''] at key
    refine Quotient.ind' fun a => ?_
    refine Quotient.ind' fun b => ?_
    exact (key a b).mpr
  · refine Quotient.ind' fun b => ?_
    obtain ⟨a, h, hb⟩ := factor b
    refine ⟨Quotient.mk'' a, ?_⟩
    rw [Quotient.map'_mk'']
    apply Quotient.sound
    apply (QuotientGroup.leftRel_apply (s := H)).mpr
    rw [hb]
    simpa only [inv_mul_cancel_left] using h.property

/-- Exact index equality in the intermediate subgroup of a matched factorisation.
`relIndex` means the cardinality of the genuine coset quotient, not a supplied
numeric invariant. -/
theorem intermediate_intersection_relIndex_eq
    {G : Type u} [Group G] (N J U : Subgroup G)
    (hNJ : N ≤ J)
    (factor : ∀ j : J, ∃ n : N, ∃ u : (J ⊓ U : Subgroup G),
      (j : G) = (n : G) * (u : G)) :
    (J ⊓ U).relIndex J = (N ⊓ U).relIndex N := by
  simp only [Subgroup.inf_relIndex_left]
  change (U.subgroupOf J).index = (U.subgroupOf N).index
  let f : N →* J := Subgroup.inclusion hNJ
  have hfactor : ∀ j : J, ∃ n : N, ∃ u : U.subgroupOf J, j = f n * (u : J) := by
    intro j
    obtain ⟨n, u, hu⟩ := factor j
    refine ⟨n, ⟨⟨(u : G), u.property.1⟩, u.property.2⟩, ?_⟩
    apply Subtype.ext
    exact hu
  have hpreimage : (U.subgroupOf J).comap f = U.subgroupOf N := by
    ext n
    rfl
  rw [← hpreimage]
  exact (index_comap_eq_of_factor f (U.subgroupOf J) hfactor).symm

/-- The strict part of the index assertion for finite groups. -/
theorem intermediate_intersection_relIndex_gt_one
    {G : Type u} [Group G] [Finite G] (N J U : Subgroup G)
    (hNJ : N ≤ J)
    (factor : ∀ j : J, ∃ n : N, ∃ u : (J ⊓ U : Subgroup G),
      (j : G) = (n : G) * (u : G))
    (hproper : N ⊓ U < N) :
    1 < (J ⊓ U).relIndex J := by
  rw [intermediate_intersection_relIndex_eq N J U hNJ factor]
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · exact Subgroup.index_ne_zero_of_finite
  · intro hOne
    exact (not_le_of_gt hproper) (Subgroup.relIndex_eq_one.mp hOne)

end Feit
