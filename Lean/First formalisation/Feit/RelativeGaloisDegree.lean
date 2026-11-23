import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Relrank

/-! The relative degree of two actual intermediate fields is the relative
index of their actual fixing subgroups. The ambient Galois extension may
be infinite; no proposed degree or orbit cardinality is an input. -/

namespace Feit.RelativeGaloisDegree

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]

theorem relative_degree_eq_index (K L : IntermediateField F E) (hKL : K ≤ L) :
    K.relfinrank L = (L.fixingSubgroup.subgroupOf K.fixingSubgroup).index := by
  let e := IntermediateField.fixingSubgroupEquiv K
  have hsub : ((IntermediateField.extendScalars hKL).fixingSubgroup).comap
      e.toMonoidHom = L.fixingSubgroup.subgroupOf K.fixingSubgroup := by
    ext σ
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      IntermediateField.mem_fixingSubgroup_iff]
    rfl
  rw [IntermediateField.relfinrank_eq_finrank_of_le hKL,
    IntermediateField.finrank_eq_fixingSubgroup_index]
  rw [← hsub]
  exact ((IntermediateField.extendScalars hKL).fixingSubgroup.index_comap_of_surjective
    e.surjective).symm

end Feit.RelativeGaloisDegree
