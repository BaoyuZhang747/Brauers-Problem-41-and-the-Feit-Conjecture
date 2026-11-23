import Feit.FiniteSchurMonomialSupportR6
import Feit.SourceUniformDualSupportR6
import Feit.SourceUniformNilpotentPartitionR6
import Feit.CenteredFactorPartitionR6
import Feit.SourceWeightedStaircaseAllocationR6

/-! The unique shortest-string allocation has the literal one-box and
residual-transpose weighted shapes of the actual chosen and remaining
centered scalar fibers. The weights are the original same-psi dual-support
degrees. The manuscript residual lambda is (a-1,a-1,a-2,...,1); the large
factor uses lambda.transpose=(a,a-1,...,2), not lambda. In the signed-Newton
convention the surviving corner is the last row, not the first row.
No top coefficient, functional identity or multiplicity is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformAllocationShapesR6
open StaircaseYoungDiagramsR2 SourceUniformNilpotentPartitionR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3

def largePartition (k a : ℕ) : YoungDiagram where
  cells := (uniformPartition k a).cells.filter (fun c => c.1 + 1 < a)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hxi,hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells,
      mem_uniformPartition] at h ⊢
    exact ⟨⟨by omega, hyj.trans_lt (h.1.2.trans_le
      (Nat.mul_le_mul_left k (Nat.sub_le_sub_left hxi a)))⟩, by omega⟩

@[simp] theorem largePartition_rowLen (k a i : ℕ) :
    (largePartition k a).rowLen i = if i+1<a then k*(a-i) else 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change ((i,j) ∈ (uniformPartition k a).cells.filter _) ↔ _
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_uniformPartition]
  split_ifs <;> omega

theorem largePartition_rows (k a : ℕ) (hk : 0<k) :
    (largePartition k a).colLen 0 = a-1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    largePartition_rowLen]
  by_cases hi : i+1<a
  · rw [if_pos hi]
    have hp := Nat.mul_pos hk (show 0<a-i by omega)
    omega
  · rw [if_neg hi]
    omega

theorem largePartition_parts (k a i : ℕ) :
    (largePartition k a).rowLen i = SourceWeightedStaircaseAllocationR6.largeCovectorParts a k i := by
  simp only [largePartition_rowLen, SourceWeightedStaircaseAllocationR6.largeCovectorParts]
  by_cases hi : i+1<a
  · rw [if_pos hi, if_pos (by omega)]
  · rw [if_neg hi, if_neg (by omega)]

def shortest (a : ℕ) (ha : 0<a) : Fin a := ⟨a-1, by omega⟩

def reflectCorner {a : ℕ} (t : Fin a) : Fin a := ⟨a-1-t.val, by have := t.isLt; omega⟩

@[simp] theorem reflectCorner_involutive {a : ℕ} (t : Fin a) :
    reflectCorner (reflectCorner t) = t := by
  apply Fin.ext
  have := t.isLt
  simp only [reflectCorner]
  omega

theorem cornerDeleted_transpose {a : ℕ} (t : Fin a) :
    (StaircaseOneBoxBranchingR6.cornerDeleted a t).transpose =
      StaircaseOneBoxBranchingR6.cornerDeleted a (reflectCorner t) := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  have := t.isLt
  simp only [YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    StaircaseOneBoxBranchingR6.mem_cornerDeleted, reflectCorner, ne_eq, Prod.mk.injEq]
  omega

theorem last_corner_eq_residual_transpose (a : ℕ) (ha : 0<a) :
    StaircaseOneBoxBranchingR6.cornerDeleted a (shortest a ha) = (residual a).transpose := by
  rw [← StaircaseOneBoxBranchingR6.cornerDeleted_zero a ha, cornerDeleted_transpose]
  rfl

private theorem shape_eq_of_rowEquiv {S : Type} [Fintype S] [DecidableEq S]
    (ls : S → ℕ) (hp : ∀ s, 0<ls s) (μ : YoungDiagram)
    (e : Row μ ≃ S) (he : ∀ i, lengths μ i = ls (e i)) :
    CenteredFactorPartitionR6.shape ls = μ := by
  let f := (CenteredJordanSumR2.shiftOperator ls ℚ).mulVecLin
  have h := ActualJordanModelUniquenessR3.actual_shift_model ℚ ls
  exact ActualPartitionModelR3.model_unique ℚ f _ _
    (JordanStringReindexR3.model_reindex ℚ ls
      (lengths (CenteredFactorPartitionR6.shape ls))
      (CenteredFactorPartitionR6.rowEquiv ls hp)
      (CenteredFactorPartitionR6.row_length ls hp) f h)
    (JordanStringReindexR3.model_reindex ℚ ls (lengths μ) e he f h)

def remainingEquiv (a : ℕ) (ha : 0<a) : Fin (a-1) ≃ Remaining (shortest a ha) where
  toFun i := ⟨⟨i.val, by omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp only [shortest] at this
    omega⟩
  invFun s := ⟨s.val.val, by
    have hs := s.val.isLt
    have hn : s.val.val ≠ a-1 := fun h => s.property (Fin.ext h)
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem chosen_partition (k a : ℕ) (hk : 0<k) (ha : 0<a)
    (b : Weight (color (uniformLengths k a) (shortest a ha))) (hb : b.val=1) :
    CenteredFactorPartitionR6.shape
      (fiberLengths (uniformLengths k a) (shortest a ha) b) = uniformPartition k 1 := by
  apply shape_eq_of_rowEquiv _ (fun s => Nat.mul_pos hk (by have := s.val.isLt; omega))
    (uniformPartition k 1)
    (((SourceUniformNilpotentPartitionR6.rowEquiv k 1 hk).trans
      (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (chosenStringsEquiv (uniformLengths k a) (shortest a ha) b hb))
  intro i
  have hi : i.val=0 := by
    have hh := i.isLt
    have he := uniformPartition_rows k 1 hk
    omega
  change (uniformPartition k 1).rowLen i.val = k*(a-(a-1))
  rw [uniformPartition_rowLen, hi]
  congr 1
  omega

theorem remaining_partition (k a : ℕ) (hk : 0<k) (ha : 0<a)
    (b : Weight (color (uniformLengths k a) (shortest a ha))) (hb : b.val=0) :
    CenteredFactorPartitionR6.shape
      (fiberLengths (uniformLengths k a) (shortest a ha) b) = largePartition k a := by
  apply shape_eq_of_rowEquiv _ (fun s => Nat.mul_pos hk (by have := s.val.isLt; omega))
    (largePartition k a)
    (((finCongr (largePartition_rows k a hk)).trans (remainingEquiv a ha)).trans
      (remainingStringsEquiv (uniformLengths k a) (shortest a ha) b hb))
  intro i
  have hi : i.val+1<a := by
    have hh := i.isLt
    have he := largePartition_rows k a hk
    omega
  change (largePartition k a).rowLen i.val = k*(a-i.val)
  rw [largePartition_rowLen, if_pos hi]

def diagramShape (n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0≤n) : Shapes n μ.card :=
  ofBounded ⟨⟨μ,rfl⟩,hμ⟩

private theorem staircase_height (a : ℕ) : (staircase a).colLen 0=a := by
  rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]

private theorem residual_transpose_height (a : ℕ) : (residual a).transpose.colLen 0≤a := by
  by_contra h
  have hc : (a,0) ∈ (residual a).transpose :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  simp only [YoungDiagram.mem_transpose, Prod.swap_prod_mk, mem_residual] at hc
  omega

def smallShape (a n : ℕ) (hn : a≤n) (ha : 2≤a) : Shapes n (staircase 1).card :=
  diagramShape n (staircase 1) (by rw [staircase_height]; omega)

def residualShape (a n : ℕ) (hn : a≤n) : Shapes n (residual a).transpose.card :=
  diagramShape n (residual a).transpose ((residual_transpose_height a).trans hn)

section Weighted
variable {O : Type*} [Fintype O] (w : O → ℕ)
  (k a n : ℕ) (hw : (∑ o,w o)=k) (hn : a≤n) (ha : 2≤a)
include hw

theorem weighted_small_diagram :
    diagram (weightedShape w (fun _ => (staircase 1).card)
      (fun _ => smallShape a n hn ha)) = uniformPartition k 1 := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    diagram_rowLen, uniformPartition_rowLen]
  by_cases hi : i<n
  · rw [dif_pos hi]
    change j<(∑ o,w o*(staircase 1).rowLen i) ↔ _
    rw [← Finset.sum_mul, hw, staircase_rowLen]
  · rw [dif_neg hi]
    have hh : 1 ≤ i := by omega
    rw [Nat.sub_eq_zero_of_le hh, Nat.mul_zero]

theorem weighted_residual_diagram :
    diagram (weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => residualShape a n hn)) = largePartition k a := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    diagram_rowLen, largePartition_rowLen]
  by_cases hi : i<n
  · rw [dif_pos hi]
    change j<(∑ o,w o*(residual a).transpose.rowLen i) ↔ _
    rw [← Finset.sum_mul, hw, residual_transpose_rowLen]
    split_ifs <;> simp
  · rw [dif_neg hi, if_neg (by omega)]

theorem weighted_small_actual (hk : 0<k)
    (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb : b.val=1) :
    diagram (weightedShape w (fun _ => (staircase 1).card)
      (fun _ => smallShape a n hn ha)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos hk (by have := s.isLt; omega)) (shortest a (by omega)) b).val := by
  rw [weighted_small_diagram w k a n hw hn ha]
  exact (chosen_partition k a hk (by omega) b hb).symm

theorem weighted_residual_actual (hk : 0<k)
    (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb : b.val=0) :
    diagram (weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => residualShape a n hn)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos hk (by have := s.isLt; omega)) (shortest a (by omega)) b).val := by
  rw [weighted_residual_diagram w k a n hw hn]
  exact (remaining_partition k a hk (by omega) b hb).symm

end Weighted

section Source
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 FiniteDualSupportAdamsR6
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 2≤a) (n : ℕ) (hn : a≤n)
  (b₁ b₀ : Weight (color (uniformLengths k a) (shortest a (by omega))))
  (hb₁ : b₁.val=1) (hb₀ : b₀.val=0)
include hb₁ hb₀

theorem linear_actual_shapes (hstable : Stable (scalarFrobenius F L) k lam) :
    let ξ := linearDualLabel F L p ψ k hkp lam a (by omega) hstable
    let w := supportDegree (scalarFrobenius F L) (rank k a).factorial (rank k a) ξ
    (diagram (weightedShape w (fun _ => (staircase 1).card)
      (fun _ => smallShape a n hn ha)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (by have := s.isLt; omega))
          (shortest a (by omega)) b₁).val) ∧
    (diagram (weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => residualShape a n hn)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (by have := s.isLt; omega))
          (shortest a (by omega)) b₀).val) := by
  dsimp only
  have hw := SourceUniformDualSupportR6.linear_support_degree F L p ψ k hkp lam a
    (by omega) hstable
  exact ⟨weighted_small_actual _ k a n hw hn ha (NeZero.pos k) b₁ hb₁,
    weighted_residual_actual _ k a n hw hn ha (NeZero.pos k) b₀ hb₀⟩

theorem unitary_actual_shapes (hstable : Stable (inverseFrobenius F L) k lam) :
    let ξ := unitaryDualLabel F L p ψ k hkp lam a (by omega) hstable
    let w := supportDegree (inverseFrobenius F L) (rank k a).factorial (rank k a) ξ
    (diagram (weightedShape w (fun _ => (staircase 1).card)
      (fun _ => smallShape a n hn ha)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (by have := s.isLt; omega))
          (shortest a (by omega)) b₁).val) ∧
    (diagram (weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => residualShape a n hn)) =
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (by have := s.isLt; omega))
          (shortest a (by omega)) b₀).val) := by
  dsimp only
  have hw := SourceUniformDualSupportR6.unitary_support_degree F L p ψ k hkp lam a
    (by omega) hstable
  exact ⟨weighted_small_actual _ k a n hw hn ha (NeZero.pos k) b₁ hb₁,
    weighted_residual_actual _ k a n hw hn ha (NeZero.pos k) b₀ hb₀⟩

end Source

end Feit.SourceUniformAllocationShapesR6
