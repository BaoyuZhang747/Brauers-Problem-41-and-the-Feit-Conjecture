import Feit.TypeA4PairRationalRootPairingR21
import Feit.TypeA4PairRootSystemR21

/-! The constructed rational root pairing spans both spaces. The same checked
integral inverse Gram matrix expresses its rational dual basis in the actual
coroots; neither spanning nor an alternative root model is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairRationalRootSystemR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20
open TypeA4PairRootDatumR21 TypeA4PairRationalRootPairingR21

theorem extend_sum (f : Fin 8 → Dual ℤ glued) :
    extend (∑ i, f i) = ∑ i, extend (f i) := by
  apply basis.ext
  intro k
  simp only [extend_basis, LinearMap.sum_apply, Int.cast_sum]

theorem dualBasis_eq_extend (i : Fin 8) :
    basis.dualBasis i = extend (rootBasis.dualBasis i) := by
  apply basis.ext
  intro k
  rw [basis.dualBasis_apply_self, extend_basis, rootBasis.dualBasis_apply_self]
  split_ifs <;> norm_num

theorem dualBasis_eq_coroot_sum (i : Fin 8) :
    basis.dualBasis i = ∑ j, (TypeA4PairRootSystemR21.inverseGram i j : ℚ) •
      corootQ (basisRoot j) := by
  rw [dualBasis_eq_extend, TypeA4PairRootSystemR21.dualBasis_eq_coroot_sum,
    extend_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact extend_zsmul (TypeA4PairRootSystemR21.inverseGram i j)
    (datum.coroot (basisRoot j))

theorem span_root_eq_top : Submodule.span ℚ (Set.range pairing.root) = ⊤ := by
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨basisRoot i, rootQ_basisRoot i⟩

theorem dualBasis_mem_coroot_span (i : Fin 8) :
    basis.dualBasis i ∈ Submodule.span ℚ (Set.range pairing.coroot) := by
  rw [dualBasis_eq_coroot_sum]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨basisRoot j, rfl⟩)

theorem span_coroot_eq_top : Submodule.span ℚ (Set.range pairing.coroot) = ⊤ := by
  apply top_unique
  rw [← basis.dualBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact dualBasis_mem_coroot_span i

theorem isRootSystem : pairing.IsRootSystem :=
  ⟨span_root_eq_top, span_coroot_eq_top⟩

theorem pairing_integer (r s : Root) :
    ∃ z : ℤ, (z : ℚ) = pairing.pairing r s :=
  ⟨datum.pairing r s, (pairing_value r s).symm⟩

end Feit.TypeA4PairRationalRootSystemR21
