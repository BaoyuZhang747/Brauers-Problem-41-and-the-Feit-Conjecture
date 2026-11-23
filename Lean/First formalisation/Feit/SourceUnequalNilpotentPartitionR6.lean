import Feit.StaircasePartitionModelR3
import Feit.PartitionUnitaryPrimaryR3
import Feit.OrdinaryUnequalLengthsR6

/-! The literal full row-sum partition k*(delta_a+delta_b), retaining the
original unequal centered strings. Its shift and signed positive nilpotent
have this Jordan model, and the same inverse-Cayley unit has this primary
partition after the given embedding and standard Gram isometry. No character
wavefront, Springer correspondence or GGGR multiplicity is asserted. -/

noncomputable section
universe u w t
namespace Feit.SourceUnequalNilpotentPartitionR6
open CenteredJordanSumR2
open PartitionJordanStringsR3 ActualPartitionModelR3 ActualJordanModelUniquenessR3
open CenteredUnitaryCayleyJordanR3 CenteredUnitaryFiltrationR2
open MatrixEigenKernelCoefficientsR3 MatrixPrimaryPartitionR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3
open scoped BigOperators

def unequalPartition (k a b : ℕ) : YoungDiagram where
  cells := (Finset.range a ×ˢ Finset.range (k * (a + b))).filter
    (fun c => c.2 < k * ((a - c.1) + (b - c.1)))
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨x, y⟩ ⟨hxi, hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h ⊢
    exact ⟨⟨lt_of_le_of_lt hxi h.1.1, lt_of_le_of_lt hyj h.1.2⟩,
      lt_of_le_of_lt hyj (h.2.trans_le (Nat.mul_le_mul_left k
        (Nat.add_le_add (Nat.sub_le_sub_left hxi a) (Nat.sub_le_sub_left hxi b))))⟩

@[simp] theorem mem_unequalPartition (k a b i j : ℕ) :
    (i, j) ∈ unequalPartition k a b ↔ i < a ∧ j < k * ((a - i) + (b - i)) := by
  change (i, j) ∈ (Finset.range a ×ˢ Finset.range (k * (a + b))).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · intro h; exact ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.trans_le (Nat.mul_le_mul_left k
      (Nat.add_le_add (Nat.sub_le a i) (Nat.sub_le b i)))⟩, h.2⟩

theorem unequalPartition_rowLen (k a b : ℕ) (hba : b ≤ a) (i : ℕ) :
    (unequalPartition k a b).rowLen i = k * ((a - i) + (b - i)) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_unequalPartition]
  by_cases hi : i < a
  · simp [hi]
  · have hai : a ≤ i := Nat.le_of_not_gt hi
    simp [hi, Nat.sub_eq_zero_of_le hai, Nat.sub_eq_zero_of_le (hba.trans hai)]

theorem unequalPartition_rows (k a b : ℕ) (hk : 0 < k) :
    (unequalPartition k a b).colLen 0 = a := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_unequalPartition]
  constructor
  · exact And.left
  · intro hi
    exact ⟨hi, OrdinaryUnequalLengthsR6.lengths_pos k a b hk ⟨i, hi⟩⟩

def rowEquiv (k a b : ℕ) (hk : 0 < k) : Row (unequalPartition k a b) ≃ Fin a :=
  finCongr (unequalPartition_rows k a b hk)

theorem row_lengths (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a)
    (i : Row (unequalPartition k a b)) :
    lengths (unequalPartition k a b) i =
      OrdinaryUnequalLengthsR6.lengths k a b (rowEquiv k a b hk i) := by
  simp [lengths, OrdinaryUnequalLengthsR6.lengths, rowEquiv,
    unequalPartition_rowLen k a b hba]

theorem rows_one_based (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a)
    (i : Row (unequalPartition k a b)) :
    lengths (unequalPartition k a b) i = if i.val + 1 ≤ b then
      k * (a + b + 2 - 2 * (i.val + 1)) else k * (a + 1 - (i.val + 1)) := by
  rw [row_lengths k a b hk hba]
  exact OrdinaryUnequalLengthsR6.lengths_one_based k a b (rowEquiv k a b hk i)

theorem unequalPartition_card (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    (unequalPartition k a b).card = FiniteSourceTwoColourTorusR6.rank k a b := by
  rw [← sum_lengths]
  simp_rw [row_lengths k a b hk hba]
  rw [(rowEquiv k a b hk).sum_comp]
  exact OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hba

variable (K : Type t) [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem hasPartitionModel_iff (f : Module.End K V) (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    HasPartitionModel K f (unequalPartition k a b) ↔
      HasStringModel K f (OrdinaryUnequalLengthsR6.lengths k a b) := by
  constructor
  · intro h
    apply JordanStringReindexR3.model_reindex K (lengths (unequalPartition k a b))
      (OrdinaryUnequalLengthsR6.lengths k a b) (rowEquiv k a b hk).symm _ f h
    intro i
    simpa using (row_lengths k a b hk hba ((rowEquiv k a b hk).symm i)).symm
  · intro h
    exact JordanStringReindexR3.model_reindex K (OrdinaryUnequalLengthsR6.lengths k a b)
      (lengths (unequalPartition k a b)) (rowEquiv k a b hk) (row_lengths k a b hk hba) f h

theorem shift_partitionModel (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    HasPartitionModel K (shiftOperator (OrdinaryUnequalLengthsR6.lengths k a b) K).mulVecLin
      (unequalPartition k a b) :=
  (hasPartitionModel_iff K _ k a b hk hba).mpr (actual_shift_model K _)

theorem positive_partitionModel (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    HasPartitionModel K (positiveElement (K := K) (OrdinaryUnequalLengthsR6.lengths k a b)).mulVecLin
      (unequalPartition k a b) :=
  (hasPartitionModel_iff K _ k a b hk hba).mpr (positiveElement_stringModel _)

theorem positive_kernel_increment (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) (r : ℕ) :
    Module.finrank K (LinearMap.ker
      (positiveElement (K := K) (OrdinaryUnequalLengthsR6.lengths k a b) ^ (r + 1)).mulVecLin) =
    Module.finrank K (LinearMap.ker
      (positiveElement (K := K) (OrdinaryUnequalLengthsR6.lengths k a b) ^ r).mulVecLin) +
        (unequalPartition k a b).colLen r := by
  rw [ActualJordanModelUniquenessR3.mulVecLin_pow,
    ActualJordanModelUniquenessR3.mulVecLin_pow]
  exact model_kernel_increment K _ _ (positive_partitionModel K k a b hk hba) r

variable (F : Type w) [Field F] [Finite F] [Algebra F K]
  (hquad : Module.finrank F K = 2)

def signedElement (k a b : ℕ) : unitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) :=
  ⟨(unipotent (OrdinaryUnequalLengthsR6.lengths k a b) F K hquad).val,
    (unipotent (OrdinaryUnequalLengthsR6.lengths k a b) F K hquad).property.1⟩

def standardElement (k a b : ℕ) :
    standardGU F K hquad (∑ i, OrdinaryUnequalLengthsR6.lengths k a b i) :=
  standardUnitaryEquiv F K hquad _ (signedElement K F hquad k a b)

theorem element_nilpotent (k a b : ℕ) :
    IsNilpotent ((signedElement K F hquad k a b).val.val - 1) :=
  unitaryFiltration_unipotent F K hquad _ 2 (by decide)
    (unipotent (OrdinaryUnequalLengthsR6.lengths k a b) F K hquad)

variable (L : Type u) [Field L] (e : K →+* L)

theorem embedded_profile_one (k a b r : ℕ) :
    profile ((signedElement K F hquad k a b).val.val.map e) 1 r =
      Module.finrank K (LinearMap.ker
        (positiveElement (K := K) (OrdinaryUnequalLengthsR6.lengths k a b) ^ r).mulVecLin) := by
  have h := MatrixEigenKernelExtensionR3.profile_embedding e
    (signedElement K F hquad k a b).val.val 1 r
  rw [map_one] at h
  apply h.trans
  change Module.finrank K (LinearMap.ker
    (((unipotent (OrdinaryUnequalLengthsR6.lengths k a b) F K hquad).val.val - (1 : K) • 1) ^ r).mulVecLin) = _
  rw [one_smul, unipotent_power_ker_eq]

variable (hJordan : NilpotentJordanBasisInput.{u, u})

theorem primary_one (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    primaryPartition hJordan ((signedElement K F hquad k a b).val.val.map e) 1 =
      unequalPartition k a b := by
  have hc (r : ℕ) :
      (primaryPartition hJordan ((signedElement K F hquad k a b).val.val.map e) 1).colLen r =
        (unequalPartition k a b).colLen r := by
    rw [primaryPartition_colLen, embedded_profile_one, embedded_profile_one,
      positive_kernel_increment K k a b hk hba, Nat.add_sub_cancel_left]
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen, hc j]

theorem primary_ne_one (k a b : ℕ) (z : L) (hz : z ≠ 1) :
    primaryPartition hJordan ((signedElement K F hquad k a b).val.val.map e) z = ⊥ := by
  apply UnipotentPrimaryPartitionR3.primaryPartition_ne_one hJordan _ _ z hz
  have h := (element_nilpotent K F hquad k a b).map e.mapMatrix
  rw [map_sub, map_one] at h
  exact h

variable [Algebra F L] [Algebra.IsAlgebraic F L]

theorem standard_primary_one (e' : K →ₐ[F] L) (k a b : ℕ) (hk : 0 < k) (hba : b ≤ a) :
    primaryPartition hJordan ((standardElement K F hquad k a b).val.val.map e') 1 =
      unequalPartition k a b := by
  rw [standardElement,
    StandardUnitaryPrimaryDataR3.primaryPartition_standardUnitaryEquiv F K L hquad e' hJordan]
  exact primary_one K F hquad L e'.toRingHom hJordan k a b hk hba

theorem standard_primary_ne_one (e' : K →ₐ[F] L) (k a b : ℕ) (z : L) (hz : z ≠ 1) :
    primaryPartition hJordan ((standardElement K F hquad k a b).val.val.map e') z = ⊥ := by
  rw [standardElement,
    StandardUnitaryPrimaryDataR3.primaryPartition_standardUnitaryEquiv F K L hquad e' hJordan]
  exact primary_ne_one K F hquad L e'.toRingHom hJordan k a b z hz

end Feit.SourceUnequalNilpotentPartitionR6
