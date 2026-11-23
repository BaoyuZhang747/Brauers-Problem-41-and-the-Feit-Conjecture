import Feit.ComplementConjugacyInputR3
import Mathlib.Tactic.Group

/-!
# Moving a complement conjugator into the normal subgroup

This is an elementary deduction from the exact reviewed general complement
conjugacy input (Isaacs, Finite Group Theory, Theorem 3.12).  It supplies no
inhabitant of that published input and assumes no character or coset slice.
-/

namespace Feit.ComplementNormalConjugatorR4

variable {G : Type*} [Group G] (N H K : Subgroup G)

theorem map_conj_member (h : H) :
    H.map (MulAut.conj h.val).toMonoidHom = H := by
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mp (H.le_normalizer h.property)

/-- An ambient conjugator of complements can be replaced by an element of N.
This step needs only the literal product decomposition N * H = G. -/
theorem normal_conjugator (hH : N.IsComplement' H) (g : G)
    (hg : H.map (MulAut.conj g).toMonoidHom = K) :
    ∃ n : N, H.map (MulAut.conj n.val).toMonoidHom = K := by
  obtain ⟨⟨n, h⟩, hn⟩ := hH.2 g
  refine ⟨n, ?_⟩
  have he : (MulAut.conj (n.val * h.val)).toMonoidHom =
      (MulAut.conj n.val).toMonoidHom.comp (MulAut.conj h.val).toMonoidHom := by
    ext x
    change (n.val * h.val) * x * (n.val * h.val)⁻¹ =
      n.val * (h.val * x * h.val⁻¹) * n.val⁻¹
    group
  rw [← hn, he, ← Subgroup.map_map, map_conj_member] at hg
  exact hg

/-- The reviewed normal Hall complement theorem now yields an N-valued witness. -/
theorem from_published_input (input : ComplementConjugacyInputR3.PublishedInput)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hcop : (Nat.card N).Coprime N.index)
    (hsolv : IsSolvable N ∨ IsSolvable (G ⧸ N))
    (H K : Subgroup G) (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ n : N, H.map (MulAut.conj n.val).toMonoidHom = K := by
  obtain ⟨g, hg⟩ := input G N hcop hsolv H K hH hK
  exact normal_conjugator N H K hH g hg

end Feit.ComplementNormalConjugatorR4
