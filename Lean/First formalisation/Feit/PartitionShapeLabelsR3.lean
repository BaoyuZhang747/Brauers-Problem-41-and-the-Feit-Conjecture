import Feit.PartitionShapeEquivalenceR3
import Feit.ActualPartitionModelR3
import Feit.FiniteSchurHomogeneityR3

/-! The padded symmetric-polynomial label and the actual Jordan partition are
the same Young diagram. Schur compatibility is literal determinant equality.
Jordan compatibility uses an explicit coordinate intertwiner deleting empty
strings, not an assumption about numerical profiles or a character labelling.
-/

noncomputable section
open scoped Matrix BigOperators
namespace Feit.PartitionShapeLabelsR3
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open PartitionJordanStringsR3 CenteredJordanSumR2 JordanStringMatricesR2

variable {n d : ℕ} (μ : Shapes n d)

theorem jacobiTrudi_eq_schur (σ : Type*) [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] :
    FiniteJacobiTrudiR3.jacobiTrudi σ R (rows μ) =
      FiniteJacobiTrudiR3.schur σ R (diagram μ) := by
  have hrows : rows μ = fun i : Fin n => (diagram μ).rowLen i.val :=
    funext fun i => (diagram_rowLen_fin μ i).symm
  rw [hrows]
  exact FiniteSchurPaddingR3.jacobiTrudi_rows_eq_schur σ R _ n (diagram_height_le μ)

theorem schurVector_eq (R : Type*) [CommRing R] :
    (FiniteSchurHomogeneityR3.schurVector R n d μ).val =
      FiniteJacobiTrudiR3.schur (Fin n) R (diagram μ) :=
  jacobiTrudi_eq_schur μ (Fin n) R

theorem schurVector_partition (R : Type*) [CommRing R] (ν : PartitionOf d) :
    (FiniteSchurHomogeneityR3.schurVector R d d ((partitionEquiv d).symm ν)).val =
      FiniteJacobiTrudiR3.schur (Fin d) R ν.val := by
  rw [schurVector_eq]
  exact congrArg (FiniteJacobiTrudiR3.schur (Fin d) R)
    (congrArg Subtype.val ((partitionEquiv d).apply_symm_apply ν))

/-- The actual cell coordinates are unchanged when zero-length rows are
discarded. The row number and the position inside each string stay literal. -/
def stringIndexEquiv : Index (lengths (diagram μ)) ≃ Index (rows μ) where
  toFun x := ⟨⟨x.1.val, lt_of_lt_of_le x.1.isLt (diagram_height_le μ)⟩,
    ⟨x.2.val, by
      have h := x.2.isLt
      change x.2.val < (diagram μ).rowLen x.1.val at h
      simpa only [diagram_rowLen_fin μ
        ⟨x.1.val, lt_of_lt_of_le x.1.isLt (diagram_height_le μ)⟩] using h⟩⟩
  invFun x := ⟨⟨x.1.val, by
      apply YoungDiagram.mem_iff_lt_colLen.mp
      apply YoungDiagram.mem_iff_lt_rowLen.mpr
      rw [diagram_rowLen_fin μ x.1]
      exact lt_of_le_of_lt (Nat.zero_le x.2.val) x.2.isLt⟩,
    ⟨x.2.val, by
      change x.2.val < (diagram μ).rowLen x.1.val
      rw [diagram_rowLen_fin μ x.1]
      exact x.2.isLt⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

@[simp] theorem stringIndexEquiv_row (x : Index (lengths (diagram μ))) :
    (stringIndexEquiv μ x).1.val = x.1.val := rfl

@[simp] theorem stringIndexEquiv_position (x : Index (lengths (diagram μ))) :
    (stringIndexEquiv μ x).2.val = x.2.val := rfl

variable (K : Type*) [Field K]

theorem shift_entry (i j : Index (lengths (diagram μ))) :
    shiftOperator (lengths (diagram μ)) K i j =
      shiftOperator (rows μ) K (stringIndexEquiv μ i) (stringIndexEquiv μ j) := by
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  by_cases hst : s = t
  · subst t
    simp [stringIndexEquiv, shiftOperator, Matrix.blockDiagonal'_apply, shift, translation]
  · have hv : s.val ≠ t.val := fun h => hst (Fin.ext h)
    simp [stringIndexEquiv, shiftOperator, Matrix.blockDiagonal'_apply, hst, Fin.ext_iff, hv]

def stringCoordinates : (Index (rows μ) → K) ≃ₗ[K] (Index (lengths (diagram μ)) → K) :=
  LinearEquiv.funCongrLeft K K (stringIndexEquiv μ)

theorem stringCoordinates_intertwines (v : Index (rows μ) → K) :
    stringCoordinates μ K ((shiftOperator (rows μ) K).mulVecLin v) =
      (shiftOperator (lengths (diagram μ)) K).mulVecLin (stringCoordinates μ K v) := by
  funext i
  change (∑ j, shiftOperator (rows μ) K (stringIndexEquiv μ i) j * v j) =
    ∑ j, shiftOperator (lengths (diagram μ)) K i j * v (stringIndexEquiv μ j)
  rw [← (stringIndexEquiv μ).sum_comp
    (fun j => shiftOperator (rows μ) K (stringIndexEquiv μ i) j * v j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift_entry μ K i j]

variable {V : Type*} [AddCommGroup V] [Module K V]

theorem hasStringModel_iff_partition (f : Module.End K V) :
    ActualJordanModelUniquenessR3.HasStringModel K f (rows μ) ↔
      ActualPartitionModelR3.HasPartitionModel K f (diagram μ) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b.trans (stringCoordinates μ K), ?_⟩
    intro v
    change stringCoordinates μ K (b (f v)) = _
    rw [hb]
    exact stringCoordinates_intertwines μ K (b v)
  · rintro ⟨b,hb⟩
    refine ⟨b.trans (stringCoordinates μ K).symm, ?_⟩
    intro v
    apply (stringCoordinates μ K).injective
    change stringCoordinates μ K ((stringCoordinates μ K).symm (b (f v))) =
      stringCoordinates μ K ((shiftOperator (rows μ) K).mulVecLin
        ((stringCoordinates μ K).symm (b v)))
    rw [LinearEquiv.apply_symm_apply, stringCoordinates_intertwines,
      LinearEquiv.apply_symm_apply, hb]

theorem padded_rows_model_iff (ν : PartitionOf d) (f : Module.End K V) :
    ActualJordanModelUniquenessR3.HasStringModel K f
      (rows ((partitionEquiv d).symm ν)) ↔
        ActualPartitionModelR3.HasPartitionModel K f ν.val := by
  rw [hasStringModel_iff_partition]
  exact congrArg (ActualPartitionModelR3.HasPartitionModel K f)
    (congrArg Subtype.val ((partitionEquiv d).apply_symm_apply ν)) ▸ Iff.rfl

theorem model_label_unique (f : Module.End K V)
    (h : ActualJordanModelUniquenessR3.HasStringModel K f (rows μ))
    (ν : YoungDiagram) (hν : ActualPartitionModelR3.HasPartitionModel K f ν) :
    diagram μ = ν :=
  ActualPartitionModelR3.model_unique K f _ ν
    ((hasStringModel_iff_partition μ K f).mp h) hν

end Feit.PartitionShapeLabelsR3
