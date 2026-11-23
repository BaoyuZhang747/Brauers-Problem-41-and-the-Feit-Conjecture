import Feit.TypeA4PairPositiveSimpleDecompositionR23
import Feit.TypeA4PairNegativeGeneratedHeightR23

/-! The original simple parameter subgroup is an actual intersection of
the positive subgroup with an inverse-simple conjugate of the negative
subgroup. The negative subgroup here is the closure of the original
opposite simple parameters; no longest-word identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleRootIntersectionR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneConjugationR21 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveSimpleDecompositionR23 TypeA4PairNegativeGeneratedHeightR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem mem_positive_conjugate_negative_iff (i : Fin 8)
    (g : (Matrix Index Index k)ˣ) :
    g ∈ positiveGenerated k ∧
        simpleUnit k i * g * (simpleUnit k i)⁻¹ ∈ negativeGenerated k ↔
      g ∈ (rootHom k i).range := by
  constructor
  · rintro ⟨hg, hgn⟩
    obtain ⟨c, hc, s, rfl⟩ := exists_factorization k i g hg
    let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
    have hcp : C c ∈ positiveGenerated k :=
      simpleUnit_positiveConjugateGenerated_map_le k i ⟨c, hc, rfl⟩
    have hx : C (rootHom k i (Multiplicative.ofAdd s)) =
        oppositeRootHom k i (Multiplicative.ofAdd (-s)) :=
      simpleUnit_rootHom_conjugation k i s
    change C (c * rootHom k i (Multiplicative.ofAdd s)) ∈ negativeGenerated k at hgn
    rw [map_mul, hx] at hgn
    have hcn : C c ∈ negativeGenerated k := by
      have hm := (negativeGenerated k).mul_mem hgn
        ((negativeGenerated k).inv_mem (oppositeRoot_mem_negativeGenerated k i (-s)))
      simpa only [mul_inv_cancel_right] using hm
    have hc1 : C c = 1 :=
      (Subgroup.disjoint_def.mp (positive_negative_disjoint k)) hcp hcn
    have hc0 : c = 1 := C.injective (hc1.trans (map_one C).symm)
    exact ⟨Multiplicative.ofAdd s, by rw [hc0, one_mul]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨root_mem_positiveGenerated k i a.toAdd, ?_⟩
    change simpleUnit k i * rootHom k i (Multiplicative.ofAdd a.toAdd) *
      (simpleUnit k i)⁻¹ ∈ negativeGenerated k
    rw [simpleUnit_rootHom_conjugation k i a.toAdd]
    exact oppositeRoot_mem_negativeGenerated k i (-a.toAdd)

theorem simple_root_intersection (i : Fin 8) :
    positiveGenerated k ⊓
        (negativeGenerated k).map (MulAut.conj ((simpleUnit k i)⁻¹)).toMonoidHom =
      (rootHom k i).range := by
  ext g
  change (g ∈ positiveGenerated k ∧
    g ∈ (negativeGenerated k).map (MulAut.conj ((simpleUnit k i)⁻¹)).toMonoidHom) ↔ _
  rw [Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, inv_inv]
  exact mem_positive_conjugate_negative_iff k i g

end Feit.TypeA4PairSimpleRootIntersectionR23
