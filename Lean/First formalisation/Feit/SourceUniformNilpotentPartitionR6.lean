import Feit.StaircasePartitionModelR3
import Feit.PartitionUnitaryPrimaryR3
import Feit.OrdinaryUniformSelectorCoordinatesR6

/-! The literal partition (ka,k(a-1),...,k) of the original uniform
centered strings. The signed positive nilpotent and its actual inverse
Cayley unit have this partition, also after the same embedding and standard
Gram isometry. This finite matrix identification does not identify the
wavefront of an irreducible character or assert a GGGR multiplicity. -/

noncomputable section
universe u w t
namespace Feit.SourceUniformNilpotentPartitionR6
open CenteredUnipotentCharacterValuesR2 CenteredJordanSumR2
open PartitionJordanStringsR3 ActualPartitionModelR3 ActualJordanModelUniquenessR3
open CenteredUnitaryCayleyJordanR3 CenteredUnitaryFiltrationR2
open MatrixEigenKernelCoefficientsR3 MatrixPrimaryPartitionR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3
open scoped BigOperators

def uniformPartition (k a : ℕ) : YoungDiagram where
  cells := (Finset.range a ×ˢ Finset.range (k * a)).filter
    (fun c => c.2 < k * (a - c.1))
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨x, y⟩ ⟨hxi, hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h ⊢
    exact ⟨⟨lt_of_le_of_lt hxi h.1.1, lt_of_le_of_lt hyj h.1.2⟩,
      lt_of_le_of_lt hyj (h.2.trans_le (Nat.mul_le_mul_left k (Nat.sub_le_sub_left hxi a)))⟩

@[simp] theorem mem_uniformPartition (k a i j : ℕ) :
    (i, j) ∈ uniformPartition k a ↔ i < a ∧ j < k * (a - i) := by
  change (i, j) ∈ (Finset.range a ×ˢ Finset.range (k * a)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.trans_le (Nat.mul_le_mul_left k (Nat.sub_le a i))⟩, h.2⟩

@[simp] theorem uniformPartition_rowLen (k a i : ℕ) :
    (uniformPartition k a).rowLen i = k * (a - i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_uniformPartition]
  by_cases hi : i < a
  · simp [hi]
  · simp [hi, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hi)]

theorem uniformPartition_rows (k a : ℕ) (hk : 0 < k) :
    (uniformPartition k a).colLen 0 = a := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_uniformPartition]
  constructor
  · exact And.left
  · intro hi
    exact ⟨hi, Nat.mul_pos hk (Nat.sub_pos_of_lt hi)⟩

def rowEquiv (k a : ℕ) (hk : 0 < k) : Row (uniformPartition k a) ≃ Fin a :=
  finCongr (uniformPartition_rows k a hk)

theorem row_lengths (k a : ℕ) (hk : 0 < k) (i : Row (uniformPartition k a)) :
    lengths (uniformPartition k a) i = uniformLengths k a (rowEquiv k a hk i) := by
  simp [lengths, uniformLengths, rowEquiv]

theorem uniformPartition_card (k a : ℕ) (hk : 0 < k) :
    (uniformPartition k a).card = OrdinaryUniformTorusLabelR6.rank k a := by
  rw [← sum_lengths]
  simp_rw [row_lengths k a hk]
  rw [(rowEquiv k a hk).sum_comp]
  exact OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a

variable (K : Type t) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem hasPartitionModel_iff (f : Module.End K V) (k a : ℕ) (hk : 0 < k) :
    HasPartitionModel K f (uniformPartition k a) ↔ HasStringModel K f (uniformLengths k a) := by
  constructor
  · intro h
    apply JordanStringReindexR3.model_reindex K (lengths (uniformPartition k a))
      (uniformLengths k a) (rowEquiv k a hk).symm _ f h
    intro i
    simpa using (row_lengths k a hk ((rowEquiv k a hk).symm i)).symm
  · intro h
    exact JordanStringReindexR3.model_reindex K (uniformLengths k a)
      (lengths (uniformPartition k a)) (rowEquiv k a hk) (row_lengths k a hk) f h

theorem shift_partitionModel (k a : ℕ) (hk : 0 < k) :
    HasPartitionModel K (shiftOperator (uniformLengths k a) K).mulVecLin
      (uniformPartition k a) :=
  (hasPartitionModel_iff K _ k a hk).mpr (actual_shift_model K _)

theorem positive_partitionModel (k a : ℕ) (hk : 0 < k) :
    HasPartitionModel K (positiveElement (K := K) (uniformLengths k a)).mulVecLin
      (uniformPartition k a) :=
  (hasPartitionModel_iff K _ k a hk).mpr (positiveElement_stringModel _)

theorem positive_kernel_increment (k a : ℕ) (hk : 0 < k) (r : ℕ) :
    Module.finrank K (LinearMap.ker
      (positiveElement (K := K) (uniformLengths k a) ^ (r + 1)).mulVecLin) =
    Module.finrank K (LinearMap.ker
      (positiveElement (K := K) (uniformLengths k a) ^ r).mulVecLin) +
        (uniformPartition k a).colLen r := by
  rw [ActualJordanModelUniquenessR3.mulVecLin_pow,
    ActualJordanModelUniquenessR3.mulVecLin_pow]
  exact model_kernel_increment K _ _ (positive_partitionModel K k a hk) r

variable (F : Type w) [Field F] [Finite F] [Algebra F K]
  (hquad : Module.finrank F K = 2)

def signedElement (k a : ℕ) : unitarySubgroup F K hquad (uniformLengths k a) :=
  ⟨(unipotent (uniformLengths k a) F K hquad).val,
    (unipotent (uniformLengths k a) F K hquad).property.1⟩

def standardElement (k a : ℕ) : standardGU F K hquad (∑ i, uniformLengths k a i) :=
  standardUnitaryEquiv F K hquad _ (signedElement K F hquad k a)

theorem element_nilpotent (k a : ℕ) :
    IsNilpotent ((signedElement K F hquad k a).val.val - 1) :=
  unitaryFiltration_unipotent F K hquad _ 2 (by decide)
    (unipotent (uniformLengths k a) F K hquad)

variable (L : Type u) [Field L] (e : K →+* L)

theorem embedded_profile_one (k a r : ℕ) :
    profile ((signedElement K F hquad k a).val.val.map e) 1 r =
      Module.finrank K (LinearMap.ker
        (positiveElement (K := K) (uniformLengths k a) ^ r).mulVecLin) := by
  have h := MatrixEigenKernelExtensionR3.profile_embedding e
    (signedElement K F hquad k a).val.val 1 r
  rw [map_one] at h
  apply h.trans
  change Module.finrank K (LinearMap.ker
    (((unipotent (uniformLengths k a) F K hquad).val.val - (1 : K) • 1) ^ r).mulVecLin) = _
  rw [one_smul, unipotent_power_ker_eq]

variable (hJordan : NilpotentJordanBasisInput.{u, u})

theorem primary_one (k a : ℕ) (hk : 0 < k) :
    primaryPartition hJordan ((signedElement K F hquad k a).val.val.map e) 1 =
      uniformPartition k a := by
  have hc (r : ℕ) :
      (primaryPartition hJordan ((signedElement K F hquad k a).val.val.map e) 1).colLen r =
        (uniformPartition k a).colLen r := by
    rw [primaryPartition_colLen, embedded_profile_one, embedded_profile_one,
      positive_kernel_increment K k a hk, Nat.add_sub_cancel_left]
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hc j]

theorem primary_ne_one (k a : ℕ) (z : L) (hz : z ≠ 1) :
    primaryPartition hJordan ((signedElement K F hquad k a).val.val.map e) z = ⊥ := by
  apply UnipotentPrimaryPartitionR3.primaryPartition_ne_one hJordan _ _ z hz
  have h := (element_nilpotent K F hquad k a).map e.mapMatrix
  rw [map_sub, map_one] at h
  exact h

variable [Algebra F L] [Algebra.IsAlgebraic F L]

theorem standard_primary_one (e' : K →ₐ[F] L) (k a : ℕ) (hk : 0 < k) :
    primaryPartition hJordan ((standardElement K F hquad k a).val.val.map e') 1 =
      uniformPartition k a := by
  rw [standardElement,
    StandardUnitaryPrimaryDataR3.primaryPartition_standardUnitaryEquiv F K L hquad e' hJordan]
  exact primary_one K F hquad L e'.toRingHom hJordan k a hk

theorem standard_primary_ne_one (e' : K →ₐ[F] L) (k a : ℕ) (z : L) (hz : z ≠ 1) :
    primaryPartition hJordan ((standardElement K F hquad k a).val.val.map e') z = ⊥ := by
  rw [standardElement,
    StandardUnitaryPrimaryDataR3.primaryPartition_standardUnitaryEquiv F K L hquad e' hJordan]
  exact primary_ne_one K F hquad L e'.toRingHom hJordan k a z hz

end Feit.SourceUniformNilpotentPartitionR6
