import Feit.UnipotentPrimaryPartitionR3
import Feit.MatrixEigenKernelExtensionR3
import Feit.PartitionUnitaryCayleyProfileR3
import Feit.StandardUnitaryPrimaryDataR3

/-! The constructed all-partition unitary Cayley element has the original
partition at eigenvalue one and empty primary partitions everywhere else.
This is proved for its actual embedded matrix and its constructed standard
GU matrix, using the actual Cayley power-kernel calculation. -/

noncomputable section
universe u w t
namespace Feit.PartitionUnitaryPrimaryR3
open PartitionJordanStringsR3 PartitionUnitaryCayleyProfileR3
open CenteredUnitaryFiltrationR2 CenteredStandardUnitaryGroupR3
open MatrixPrimaryPartitionR3 MatrixEigenKernelCoefficientsR3 MatrixEigenKernelExtensionR3
open UnipotentPrimaryPartitionR3 NilpotentJordanBasisInputR3 StandardUnitaryPrimaryDataR3
open scoped BigOperators

variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (μ : YoungDiagram)

def signedElement : unitarySubgroup F K hquad (lengths μ) :=
  ⟨(unitaryElement F K hquad μ).val, (unitaryElement F K hquad μ).property.1⟩

def standardElement : standardGU F K hquad (∑ s, lengths μ s) :=
  standardUnitaryEquiv F K hquad (lengths μ) (signedElement F K hquad μ)

theorem element_nilpotent : IsNilpotent ((signedElement F K hquad μ).val.val - 1) :=
  unitaryFiltration_unipotent F K hquad (lengths μ) 2 (by decide) (unitaryElement F K hquad μ)

variable (L : Type u) [Field L] (e : K →+* L)

theorem embedded_nilpotent : IsNilpotent ((signedElement F K hquad μ).val.val.map e - 1) := by
  have h := (element_nilpotent F K hquad μ).map e.mapMatrix
  rw [map_sub, map_one] at h
  exact h

theorem embedded_profile_one (k : ℕ) :
    profile ((signedElement F K hquad μ).val.val.map e) 1 k =
      Module.finrank K (LinearMap.ker (((unitaryElement F K hquad μ).val.val - 1) ^ k).mulVecLin) := by
  have h := profile_embedding e (signedElement F K hquad μ).val.val 1 k
  rw [map_one] at h
  apply h.trans
  change Module.finrank K (LinearMap.ker
    (((unitaryElement F K hquad μ).val.val - (1 : K) • 1) ^ k).mulVecLin) = _
  rw [one_smul]

variable (hJordan : NilpotentJordanBasisInput.{u, u})

theorem primary_one :
    primaryPartition hJordan ((signedElement F K hquad μ).val.val.map e) 1 = μ := by
  have hc (k : ℕ) :
      (primaryPartition hJordan ((signedElement F K hquad μ).val.val.map e) 1).colLen k = μ.colLen k := by
    rw [primaryPartition_colLen, embedded_profile_one, embedded_profile_one,
      power_kernel_increment, Nat.add_sub_cancel_left]
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hc j]

theorem primary_ne_one (a : L) (ha : a ≠ 1) :
    primaryPartition hJordan ((signedElement F K hquad μ).val.val.map e) a = ⊥ :=
  primaryPartition_ne_one hJordan _ (embedded_nilpotent F K hquad μ L e) a ha

variable [Algebra F L] [Algebra.IsAlgebraic F L]

theorem standard_primary (e' : K →ₐ[F] L) (a : L) :
    primaryPartition hJordan ((standardElement F K hquad μ).val.val.map e') a =
      primaryPartition hJordan ((signedElement F K hquad μ).val.val.map e') a :=
  primaryPartition_standardUnitaryEquiv F K L hquad e' hJordan (lengths μ)
    (signedElement F K hquad μ) a

theorem standard_primary_one (e' : K →ₐ[F] L) :
    primaryPartition hJordan ((standardElement F K hquad μ).val.val.map e') 1 = μ := by
  rw [standard_primary]
  exact primary_one F K hquad μ L e'.toRingHom hJordan

theorem standard_primary_ne_one (e' : K →ₐ[F] L) (a : L) (ha : a ≠ 1) :
    primaryPartition hJordan ((standardElement F K hquad μ).val.val.map e') a = ⊥ := by
  rw [standard_primary]
  exact primary_ne_one F K hquad μ L e'.toRingHom hJordan a ha

end Feit.PartitionUnitaryPrimaryR3
