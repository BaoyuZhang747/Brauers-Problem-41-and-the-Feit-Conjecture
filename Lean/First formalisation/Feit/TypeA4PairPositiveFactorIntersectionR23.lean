import Feit.TypeA4PairSimpleRootIntersectionR23

/-! The original K_i factor is the intersection of U with its inverse-simple
conjugate. Its product with the original X_i parameter has unique coordinates.
Neither normality nor a prescribed complement is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveFactorIntersectionR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRankOneConjugationR21 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairPositiveSimpleDecompositionR23 TypeA4PairNegativeGeneratedHeightR23
open TypeA4PairSimpleRootIntersectionR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem mem_positive_conjugate_positive_iff (i : Fin 8)
    (g : (Matrix Index Index k)ˣ) :
    g ∈ positiveGenerated k ∧
        simpleUnit k i * g * (simpleUnit k i)⁻¹ ∈ positiveGenerated k ↔
      g ∈ positiveConjugateGenerated k i := by
  constructor
  · rintro ⟨hg, hgp⟩
    obtain ⟨c, hc, s, rfl⟩ := exists_factorization k i g hg
    let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
    have hcp : C c ∈ positiveGenerated k :=
      simpleUnit_positiveConjugateGenerated_map_le k i ⟨c, hc, rfl⟩
    change C (c * rootHom k i (Multiplicative.ofAdd s)) ∈ positiveGenerated k at hgp
    rw [map_mul] at hgp
    have hxp : C (rootHom k i (Multiplicative.ofAdd s)) ∈ positiveGenerated k := by
      have hm := (positiveGenerated k).mul_mem ((positiveGenerated k).inv_mem hcp) hgp
      simpa only [inv_mul_cancel_left] using hm
    have hxn : C (rootHom k i (Multiplicative.ofAdd s)) ∈ negativeGenerated k := by
      change simpleUnit k i * rootHom k i (Multiplicative.ofAdd s) *
        (simpleUnit k i)⁻¹ ∈ negativeGenerated k
      rw [simpleUnit_rootHom_conjugation k i s]
      exact oppositeRoot_mem_negativeGenerated k i (-s)
    have hx1 : C (rootHom k i (Multiplicative.ofAdd s)) = 1 :=
      (Subgroup.disjoint_def.mp (positive_negative_disjoint k)) hxp hxn
    have hx0 : rootHom k i (Multiplicative.ofAdd s) = 1 :=
      C.injective (hx1.trans (map_one C).symm)
    simpa only [hx0, mul_one] using hc
  · intro hg
    refine ⟨positiveConjugateGenerated_le_positive k i hg, ?_⟩
    exact simpleUnit_positiveConjugateGenerated_map_le k i ⟨g, hg, rfl⟩

theorem positive_factor_intersection (i : Fin 8) :
    positiveGenerated k ⊓
        (positiveGenerated k).map (MulAut.conj ((simpleUnit k i)⁻¹)).toMonoidHom =
      positiveConjugateGenerated k i := by
  ext g
  change (g ∈ positiveGenerated k ∧
    g ∈ (positiveGenerated k).map (MulAut.conj ((simpleUnit k i)⁻¹)).toMonoidHom) ↔ _
  rw [Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, inv_inv]
  exact mem_positive_conjugate_positive_iff k i g

theorem positive_factor_root_disjoint (i : Fin 8) :
    Disjoint (positiveConjugateGenerated k i) (rootHom k i).range := by
  apply Subgroup.disjoint_def.mpr
  intro g hg hr
  let C : MulAut (Matrix Index Index k)ˣ := MulAut.conj (simpleUnit k i)
  have hcp : C g ∈ positiveGenerated k :=
    simpleUnit_positiveConjugateGenerated_map_le k i ⟨g, hg, rfl⟩
  have hcn : C g ∈ negativeGenerated k :=
    ((mem_positive_conjugate_negative_iff k i g).mpr hr).2
  have hc1 : C g = 1 :=
    (Subgroup.disjoint_def.mp (positive_negative_disjoint k)) hcp hcn
  exact C.injective (hc1.trans (map_one C).symm)

theorem factorization_eq_iff (i : Fin 8) (c d : (Matrix Index Index k)ˣ)
    (hc : c ∈ positiveConjugateGenerated k i) (hd : d ∈ positiveConjugateGenerated k i)
    (s t : k) :
    c * rootHom k i (Multiplicative.ofAdd s) = d * rootHom k i (Multiplicative.ofAdd t) ↔
      c = d ∧ s = t := by
  constructor
  · intro he
    let a : positiveConjugateGenerated k i × (rootHom k i).range :=
      (⟨c, hc⟩, ⟨rootHom k i (Multiplicative.ofAdd s), ⟨Multiplicative.ofAdd s, rfl⟩⟩)
    let b : positiveConjugateGenerated k i × (rootHom k i).range :=
      (⟨d, hd⟩, ⟨rootHom k i (Multiplicative.ofAdd t), ⟨Multiplicative.ofAdd t, rfl⟩⟩)
    have hab : a = b := by
      apply Subgroup.mul_injective_of_disjoint (positive_factor_root_disjoint k i)
      exact he
    have hcd : c = d := congrArg (fun z : positiveConjugateGenerated k i ×
      (rootHom k i).range => (z.1 : (Matrix Index Index k)ˣ)) hab
    have hst : rootHom k i (Multiplicative.ofAdd s) =
        rootHom k i (Multiplicative.ofAdd t) := congrArg
      (fun z : positiveConjugateGenerated k i × (rootHom k i).range =>
        (z.2 : (Matrix Index Index k)ˣ)) hab
    exact ⟨hcd, congrArg Multiplicative.toAdd (rootHom_injective k i hst)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem existsUnique_factorization (i : Fin 8) (g : (Matrix Index Index k)ˣ)
    (hg : g ∈ positiveGenerated k) :
    ∃! z : positiveConjugateGenerated k i × k,
      g = z.1.val * rootHom k i (Multiplicative.ofAdd z.2) := by
  obtain ⟨c, hc, s, he⟩ := exists_factorization k i g hg
  refine ⟨(⟨c, hc⟩, s), he, ?_⟩
  intro z hz
  have hh := (factorization_eq_iff k i z.1.val c z.1.prop hc z.2 s).mp
    (hz.symm.trans he)
  exact Prod.ext (Subtype.ext hh.1) hh.2

end Feit.TypeA4PairPositiveFactorIntersectionR23
