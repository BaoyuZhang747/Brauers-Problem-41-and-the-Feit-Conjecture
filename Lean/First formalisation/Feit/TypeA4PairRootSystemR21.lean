import Feit.TypeA4PairRootDatumR21

/-! The actual coroots span the full integral dual lattice. An explicit integer
inverse of the existing E8 Gram matrix expresses each dual basis vector as a
sum of actual coroots; no unimodularity or root-system hypothesis is supplied. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairRootSystemR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21

def inverseGram : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
     5, 8, 10, 15, 12, 9, 6, 3;
     7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6;
     8, 12, 16, 24, 20, 15, 10, 5;
     6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3;
     2, 3, 4, 6, 5, 4, 3, 2]

theorem inverseGram_mul (i j : Fin 8) :
    (∑ k, inverseGram i k * CartanMatrix.E₈ k j) = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem dualBasis_eq_coroot_sum (i : Fin 8) :
    rootBasis.dualBasis i = ∑ j, inverseGram i j • datum.coroot (basisRoot j) := by
  apply rootBasis.ext
  intro k
  rw [rootBasis.dualBasis_apply_self]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  change (if k = i then 1 else 0) =
    ∑ j, inverseGram i j * pairingHom (rootBasis j) (rootBasis k)
  simp only [pairingHom_basis]
  exact (inverseGram_mul i k).symm

theorem dualBasis_mem_coroot_span (i : Fin 8) :
    rootBasis.dualBasis i ∈ Submodule.span ℤ (Set.range datum.coroot) := by
  rw [dualBasis_eq_coroot_sum]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨basisRoot j, rfl⟩)

theorem span_coroot_eq_top : Submodule.span ℤ (Set.range datum.coroot) = ⊤ := by
  apply top_unique
  rw [← rootBasis.dualBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact dualBasis_mem_coroot_span i

theorem isRootSystem : datum.IsRootSystem :=
  ⟨TypeA4PairRootDatumR21.span_root_eq_top, span_coroot_eq_top⟩

end Feit.TypeA4PairRootSystemR21
