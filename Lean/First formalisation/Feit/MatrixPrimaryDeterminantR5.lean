import Feit.MatrixUnitPrimarySupportR3
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Determinants from the actual primary partitions of a matrix.
The primary partition cardinality is its generalized-eigenspace dimension,
hence the characteristic-polynomial root multiplicity. The determinant is
therefore the product of the actual eigenvalues with those cardinalities.
For a matrix unit, the existing nonzero-support equivalence removes zero.
Only the existing general nilpotent Jordan input names the partition; no
determinant formula, eigenvalue list or class parametrization is supplied.
-/

noncomputable section
open scoped BigOperators
universe u v
namespace Feit.MatrixPrimaryDeterminantR5
open MatrixPrimaryPartitionR3 MatrixPrimarySupportR3 MatrixUnitPrimarySupportR3
open NilpotentJordanBasisInputR3

variable (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]

theorem primaryPartition_card_rootMultiplicity (A : Matrix I I K) (a : K) :
    (primaryPartition hJordan A a).card = A.charpoly.rootMultiplicity a := by
  rw [primaryPartition_card_dimension]
  change Module.finrank K (Module.End.maxGenEigenspace A.mulVecLin a) = _
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

theorem primaryPartition_ne_bot_iff_mem_roots (A : Matrix I I K) (a : K) :
    primaryPartition hJordan A a ≠ ⊥ ↔ a ∈ A.charpoly.roots := by
  classical
  calc
    _ ↔ (primaryPartition hJordan A a).card ≠ 0 :=
      not_congr (diagram_card_eq_zero _).symm
    _ ↔ 0 < A.charpoly.roots.count a := by
      rw [primaryPartition_card_rootMultiplicity, Polynomial.count_roots]
      exact Nat.pos_iff_ne_zero.symm
    _ ↔ _ := Multiset.count_pos

theorem det_eq_prod_primary [IsAlgClosed K] (A : Matrix I I K) :
    A.det = ∏ a : Support hJordan A,
      a.val ^ (primaryPartition hJordan A a.val).card := by
  classical
  rw [Matrix.det_eq_prod_roots_charpoly, Finset.prod_multiset_count]
  calc
    (∏ a ∈ A.charpoly.roots.toFinset, a ^ A.charpoly.roots.count a) =
        ∏ a : Support hJordan A, a.val ^ A.charpoly.roots.count a.val := by
      apply Finset.prod_subtype
      intro a
      simpa only [Multiset.mem_toFinset] using
        (primaryPartition_ne_bot_iff_mem_roots hJordan A a).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a _
      rw [Polynomial.count_roots, primaryPartition_card_rootMultiplicity]

theorem det_eq_prod_unit_primary [IsAlgClosed K] (g : (Matrix I I K)ˣ) :
    g.val.det = ∏ a : UnitSupport hJordan g.val,
      (a.val : K) ^ (primaryPartition hJordan g.val (a.val : K)).card := by
  rw [det_eq_prod_primary hJordan]
  exact (Fintype.prod_equiv (unitSupportEquiv hJordan g)
    (fun a => (a.val : K) ^ (primaryPartition hJordan g.val (a.val : K)).card)
    (fun a => a.val ^ (primaryPartition hJordan g.val a.val).card)
    (fun _ => rfl)).symm

end Feit.MatrixPrimaryDeterminantR5
