import Feit.TypeA4PairPositiveTorusSubgroupR23
import Feit.TypeA4PairRankOneConjugationR21

/-! Each original simple Weyl unit fails to normalize the constructed B=T*U.
The opposite parameter has a literal forbidden matrix entry. This works in
characteristic two and does not assume a global normalizer or BN-pair. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveBNontrivialR23
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneConjugationR21 TypeA4PairTorusMatricesR21
open TypeA4PairPositiveRootHeightR23 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveTorusSubgroupR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem positiveB_entry_eq_zero (v : (Matrix Index Index k)ˣ)
    (hv : v ∈ positiveB k) (a b : Index) (hab : height a < height b) :
    v.val a b = 0 := by
  obtain ⟨t, ⟨c, rfl⟩, u, hu, rfl⟩ := (mem_positiveB_iff k v).mp hv
  have hne : a ≠ b := by
    intro h
    subst b
    exact (lt_irrefl _ hab)
  change ((torusUnit k c.toAdd).val * u.val) a b = 0
  rw [torusUnit_val, Matrix.diagonal_mul,
    hasPositiveHeight_of_mem k u hu a b (le_of_lt hab),
    Matrix.one_apply_ne hne, mul_zero]

theorem oppositeRootHom_entry (i : Fin 8) (s : k) :
    (oppositeRootHom k i (Multiplicative.ofAdd s)).val
      (.inl i) (.inr (basisRoot i)) = s := by
  change (rootHom k i (Multiplicative.ofAdd s)).val
    (.inl i) (.inr (negative (basisRoot i))) = s
  exact rootHom_entry k i s

theorem oppositeRootHom_mem_positiveB_iff (i : Fin 8) (s : k) :
    oppositeRootHom k i (Multiplicative.ofAdd s) ∈ positiveB k ↔ s = 0 := by
  constructor
  · intro h
    have hh : height (.inl i) < height (.inr (basisRoot i)) := by
      change (0 : ℤ) < height (.inr (basisRoot i))
      rw [height_basis]
      norm_num
    have he := positiveB_entry_eq_zero k _ h (.inl i) (.inr (basisRoot i)) hh
    rwa [oppositeRootHom_entry] at he
  · rintro rfl
    change oppositeRootHom k i 1 ∈ positiveB k
    rw [map_one]
    exact (positiveB k).one_mem

theorem simpleUnit_not_mem_normalizer_positiveB [Nontrivial k] (i : Fin 8) :
    simpleUnit k i ∉ Subgroup.normalizer (positiveB k : Set (Matrix Index Index k)ˣ) := by
  intro hn
  have hx : rootHom k i (Multiplicative.ofAdd (1 : k)) ∈ positiveB k :=
    (show positiveGenerated k ≤ positiveB k from le_sup_right)
      (root_mem_positiveGenerated k i 1)
  have hy := ((Subgroup.mem_normalizer_iff.mp hn) _).mp hx
  rw [simpleUnit_rootHom_conjugation] at hy
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : k) ≠ 0))
    ((oppositeRootHom_mem_positiveB_iff k i (-1)).mp hy)

theorem simpleUnit_conjugate_positiveB_ne [Nontrivial k] (i : Fin 8) :
    (positiveB k).map (MulAut.conj (simpleUnit k i)) ≠ positiveB k := by
  intro h
  exact simpleUnit_not_mem_normalizer_positiveB k i
    (Subgroup.mem_normalizer_iff_map_conj_eq.mpr h)

end Feit.TypeA4PairPositiveBNontrivialR23
