import Feit.CenteredUnitaryCayleyJordanR3
import Feit.ActualPartitionModelR3

/-! Literal partition labels for the positive centered unitary nilpotent and
the complete power-kernel profile of its constructed inverse Cayley unit.
This is a finite matrix statement, without an orbit-density or GGGR premise. -/

noncomputable section
namespace Feit.PartitionUnitaryCayleyProfileR3
open PartitionJordanStringsR3 CenteredUnitaryCayleyJordanR3 ActualPartitionModelR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (μ : YoungDiagram)

theorem positiveElement_partitionModel :
    HasPartitionModel K (positiveElement (K := K) (lengths μ)).mulVecLin μ :=
  positiveElement_stringModel (lengths μ)

/-- The same actual rational unitary element for every row partition,
including repeated rows and the empty partition. -/
abbrev unitaryElement := unipotent (lengths μ) F K hquad

theorem power_ker_finrank (k : ℕ) :
    Module.finrank K (LinearMap.ker (((unitaryElement F K hquad μ).val.val - 1) ^ k).mulVecLin) =
      ∑ i, min (lengths μ i) k :=
  unipotent_power_ker_finrank _ _ _ _ _

theorem power_kernel_increment (k : ℕ) :
    Module.finrank K (LinearMap.ker (((unitaryElement F K hquad μ).val.val - 1) ^ (k + 1)).mulVecLin) =
      Module.finrank K (LinearMap.ker (((unitaryElement F K hquad μ).val.val - 1) ^ k).mulVecLin) +
        μ.colLen k := by
  simpa only [PartitionJordanKernelR3.column_count] using
    unipotent_power_kernel_increment (lengths μ) F K hquad k

/-- Any genuine Jordan partition model of the constructed unit is the
original partition. The proof compares the derived kernels, not a supplied
partition or kernel-profile identification. -/
theorem partition_model_unique (ν : YoungDiagram)
    (hν : HasPartitionModel K ((unitaryElement F K hquad μ).val.val - 1).mulVecLin ν) :
    ν = μ := by
  apply model_unique_of_kernel_dimensions K _ _ ν μ hν
    (positiveElement_partitionModel (K := K) μ)
  intro k
  rw [← ActualJordanModelUniquenessR3.mulVecLin_pow,
    ← ActualJordanModelUniquenessR3.mulVecLin_pow]
  exact unipotent_power_ker_eq (lengths μ) F K hquad k ▸ rfl

end Feit.PartitionUnitaryCayleyProfileR3
