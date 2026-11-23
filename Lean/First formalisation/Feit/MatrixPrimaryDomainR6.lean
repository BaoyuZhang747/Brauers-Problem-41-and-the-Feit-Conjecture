import Feit.MatrixPrimaryPartitionR3
import Feit.MatrixUnitaryEigenKernelFrobeniusR3
import Feit.FiniteTorusDomainActionR6
import Feit.FinitePrimaryBasisIndicesR3
import Feit.MultialphabetPermutationR6
import Feit.MultialphabetIndexRestrictionR6

/-! Actual primary partitions under matrix domain automorphisms. Inverse
transpose is proved from the original generalized kernels, and coefficient
maps use the literal embedding square. No conjugacy classification, supplied
matrix label, or character covariance is assumed. -/

noncomputable section
universe u v w
namespace Feit.MatrixPrimaryDomainR6
open MatrixPrimaryPartitionR3 MatrixEigenKernelCoefficientsR3
open MatrixGraphFrobeniusR3 MatrixEigenKernelTransposeR3 MatrixEigenKernelInverseR3
open NilpotentJordanBasisInputR3 FiniteTorusDomainActionR6
open FiniteMatrixPrimaryOrbitsR3 BoundedMatrixPrimaryDataR3
open FiniteFieldFixedMatricesR3

section General
variable {L : Type u} [Field L] {I : Type v} [Fintype I] [DecidableEq I]
  (hJordan : NilpotentJordanBasisInput.{u,max u v})

theorem primaryPartition_transpose (A : Matrix I I L) (a : L) :
    primaryPartition hJordan A.transpose a = primaryPartition hJordan A a := by
  apply primaryPartition_eq_of_profiles
  exact profile_transpose A a

theorem primaryPartition_inverse (g : (Matrix I I L)ˣ) (a : Lˣ) :
    primaryPartition hJordan g.inv (a⁻¹ : Lˣ) = primaryPartition hJordan g.val a := by
  apply primaryPartition_eq_of_profiles
  simpa only [Units.val_inv_eq_inv_val] using profile_inverse g a a.ne_zero

theorem primaryPartition_inverseTranspose (g : (Matrix I I L)ˣ) (a : Lˣ) :
    primaryPartition hJordan (inverseTranspose g).val (a⁻¹ : Lˣ) =
      primaryPartition hJordan g.val a := by
  change primaryPartition hJordan g.inv.transpose _ = _
  rw [primaryPartition_transpose, primaryPartition_inverse]

theorem primaryPartition_twisted (σ : L ≃+* L) (H g : (Matrix I I L)ˣ) (a : Lˣ) :
    primaryPartition hJordan (twisted σ H g).val (σ a)⁻¹ =
      primaryPartition hJordan g.val a := by
  apply primaryPartition_eq_of_profiles
  exact MatrixUnitaryEigenKernelFrobeniusR3.profile_twisted σ H g a a.ne_zero

end General

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hJordan : NilpotentJordanBasisInput.{u,max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

theorem units_commute_frobenius (σ : L ≃+* L) :
    Commute (scalarFrobenius F L) (Units.mapEquiv σ.toMulEquiv) := by
  ext x
  change (qFrobeniusEquiv F L) (σ (x : L)) = σ ((qFrobeniusEquiv F L) (x : L))
  rw [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,
    FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply, map_pow]

theorem inverse_commute_frobenius : Commute (scalarFrobenius F L) (MulEquiv.inv Lˣ) := by
  apply MulEquiv.ext
  intro x
  exact map_inv (scalarFrobenius F L) x

theorem linearDegree_domain (a : MulAut Lˣ) (hc : Commute (scalarFrobenius F L) a)
    (n : ℕ) (o : FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L n) :
    FiniteScalarFrobeniusOrbitsR3.linearDegree F L
      (scalarEquiv (scalarFrobenius F L) a hc n o) =
      FiniteScalarFrobeniusOrbitsR3.linearDegree F L o :=
  scalarEquiv_degree _ _ _ _ o

theorem unitaryDegree_domain (a : MulAut Lˣ)
    (hc : Commute (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) a)
    (n : ℕ) (o : FiniteScalarFrobeniusOrbitsR3.UnitaryOrbits F L n) :
    FiniteScalarFrobeniusOrbitsR3.unitaryDegree F L
      (scalarEquiv (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) a hc n o) =
      FiniteScalarFrobeniusOrbitsR3.unitaryDegree F L o :=
  scalarEquiv_degree _ _ _ _ o

theorem linear_primary_coefficients (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (g : (Matrix I I F)ˣ) (a : L) :
    primaryPartition hJordan ((coefficients τ g).val.map (algebraMap F L)) (σ a) =
      primaryPartition hJordan (g.val.map (algebraMap F L)) a := by
  have he : (coefficients τ g).val.map (algebraMap F L) =
      (g.val.map (algebraMap F L)).map σ := by
    ext i j
    exact (hs (g.val i j)).symm
  rw [he]
  exact primaryPartition_coefficients hJordan σ _ a

theorem linearData_coefficients (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (g : (Matrix I I F)ˣ)
    (o : FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L (Fintype.card I)) :
    linearData F L hJordan (coefficients τ g)
      (scalarEquiv (scalarFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
        (units_commute_frobenius F L σ) (Fintype.card I) o) =
      linearData F L hJordan g o := by
  rcases o with ⟨o,ho⟩
  induction o using Quotient.inductionOn with
  | h a => exact linear_primary_coefficients F L hJordan τ σ hs g a

theorem linearData_inverseTranspose (g : (Matrix I I F)ˣ)
    (o : FiniteScalarFrobeniusOrbitsR3.LinearOrbits F L (Fintype.card I)) :
    linearData F L hJordan (inverseTranspose g)
      (scalarEquiv (scalarFrobenius F L) (MulEquiv.inv Lˣ)
        (inverse_commute_frobenius F L) (Fintype.card I) o) =
      linearData F L hJordan g o := by
  rcases o with ⟨o,ho⟩
  induction o using Quotient.inductionOn with
  | h a =>
    change primaryPartition hJordan (g.inv.transpose.map (algebraMap F L))
      (a⁻¹ : Lˣ) = primaryPartition hJordan (g.val.map (algebraMap F L)) a
    change primaryPartition hJordan (g.inv.map (algebraMap F L)).transpose _ = _
    rw [primaryPartition_transpose]
    exact primaryPartition_inverse hJordan
      (FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L) g) a

variable [IsAlgClosed L]

theorem linearIndex_coefficients (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (g : (Matrix I I F)ˣ) :
    FinitePrimaryBasisIndicesR3.linearIndex F L hJordan (coefficients τ g) =
      MultialphabetPermutationR6.indexMap
        (FiniteScalarFrobeniusOrbitsR3.linearDegree F L) (Fintype.card I) (Fintype.card I)
        (scalarEquiv (scalarFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
          (units_commute_frobenius F L σ) (Fintype.card I))
        (linearDegree_domain F L _ _ _) (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan g) := by
  classical
  apply MultialphabetIndexRestrictionR6.labels_injective
  funext o
  obtain ⟨o,rfl⟩ := (scalarEquiv (scalarFrobenius F L) (Units.mapEquiv σ.toMulEquiv)
    (units_commute_frobenius F L σ) (Fintype.card I)).surjective o
  rw [MultialphabetPermutationR6.indexMap_labels]
  change FinitePrimaryBasisIndicesR3.labels _ _ _ _ = FinitePrimaryBasisIndicesR3.labels _ _ _ _
  rw [FinitePrimaryBasisIndicesR3.labels_linearIndex, FinitePrimaryBasisIndicesR3.labels_linearIndex]
  exact linearData_coefficients F L hJordan τ σ hs g o

theorem linearIndex_inverseTranspose (g : (Matrix I I F)ˣ) :
    FinitePrimaryBasisIndicesR3.linearIndex F L hJordan (inverseTranspose g) =
      MultialphabetPermutationR6.indexMap
        (FiniteScalarFrobeniusOrbitsR3.linearDegree F L) (Fintype.card I) (Fintype.card I)
        (scalarEquiv (scalarFrobenius F L) (MulEquiv.inv Lˣ)
          (inverse_commute_frobenius F L) (Fintype.card I))
        (linearDegree_domain F L _ _ _) (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan g) := by
  classical
  apply MultialphabetIndexRestrictionR6.labels_injective
  funext o
  obtain ⟨o,rfl⟩ := (scalarEquiv (scalarFrobenius F L) (MulEquiv.inv Lˣ)
    (inverse_commute_frobenius F L) (Fintype.card I)).surjective o
  rw [MultialphabetPermutationR6.indexMap_labels]
  change FinitePrimaryBasisIndicesR3.labels _ _ _ _ = FinitePrimaryBasisIndicesR3.labels _ _ _ _
  rw [FinitePrimaryBasisIndicesR3.labels_linearIndex, FinitePrimaryBasisIndicesR3.labels_linearIndex]
  exact linearData_inverseTranspose F L hJordan g o

end Linear
end Feit.MatrixPrimaryDomainR6
