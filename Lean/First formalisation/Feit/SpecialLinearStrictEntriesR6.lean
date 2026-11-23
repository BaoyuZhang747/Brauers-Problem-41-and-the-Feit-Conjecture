import Feit.SpecialLinearWeightedTriangularR6

/-! The actual strict kernel is parametrized by precisely the positive-weight
entries over every commutative ring. The matrix is literally 1+N; determinant
one and inverse existence follow from the already proved triangular determinant
formula, rather than any supplied unipotence or invertibility condition. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictEntriesR6
open Matrix SpecialLinearWeightedTriangularR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

abbrev PositiveEntry := {ij : I×I // w ij.2<w ij.1}

def strictMatrix (x : PositiveEntry I w → A) : Matrix I I A :=
  fun i j => if h : w j<w i then x ⟨(i,j),h⟩ else 0

def unitMatrix (x : PositiveEntry I w → A) : Matrix I I A := 1+strictMatrix I w A x

theorem unitMatrix_triangular (x : PositiveEntry I w → A) :
    (unitMatrix I w A x).BlockTriangular (fun i => -w i) := by
  intro i j hij
  have h : w i<w j := neg_lt_neg_iff.mp hij
  have hne : i≠j := fun he => (ne_of_lt h) (congrArg w he)
  simp [unitMatrix,strictMatrix,Matrix.one_apply,hne,not_lt_of_gt h]

theorem unitMatrix_diagonal (x : PositiveEntry I w → A) :
    GeneralLinearWeightedTriangularR6.diagonalPart I w A (unitMatrix I w A x)=1 := by
  ext i j
  by_cases hij:w i=w j
  · simp [GeneralLinearWeightedTriangularR6.diagonalPart,unitMatrix,strictMatrix,hij]
  · have hne : i≠j := fun he => hij (congrArg w he)
    simp [GeneralLinearWeightedTriangularR6.diagonalPart,hij,Matrix.one_apply,hne]

theorem unitMatrix_det (x : PositiveEntry I w → A) : (unitMatrix I w A x).det=1 := by
  rw [← GeneralLinearWeightedTriangularR6.diagonalPart_det I w A _ (unitMatrix_triangular I w A x),
    unitMatrix_diagonal,Matrix.det_one]

def assemble (x : PositiveEntry I w → A) : strictKernel I w A :=
  ⟨⟨⟨unitMatrix I w A x,unitMatrix_det I w A x⟩,unitMatrix_triangular I w A x⟩,by
    apply Subtype.ext
    apply Subtype.ext
    exact unitMatrix_diagonal I w A x⟩

def entries (g : strictKernel I w A) : PositiveEntry I w → A :=
  fun ij => g.val.val.val ij.val.1 ij.val.2

theorem assemble_entry (x : PositiveEntry I w → A) (i j : I) :
    (assemble I w A x).val.val.val i j=(1 : Matrix I I A) i j+
      if h : w j<w i then x ⟨(i,j),h⟩ else 0 := rfl

theorem entries_assemble (x : PositiveEntry I w → A) : entries I w A (assemble I w A x)=x := by
  funext ij
  have hne : ij.val.1≠ij.val.2 := fun h => (ne_of_lt ij.property) (congrArg w h.symm)
  simp [entries,assemble_entry,ij.property,Matrix.one_apply,hne]

theorem kernel_entry (g : strictKernel I w A) (i j : I) (hij : w i≤w j) :
    g.val.val.val i j=(1 : Matrix I I A) i j := by
  have h : specialInclusion I w A g.val∈GeneralLinearWeightedTriangularR6.strictKernel I w A := by
    change GeneralLinearWeightedTriangularR6.projection I w A (specialInclusion I w A g.val)=1
    rw [← projection_toGL,g.property,map_one]
  exact sub_eq_zero.mp (GeneralLinearWeightedTriangularR6.strict_entries I w A
    ⟨specialInclusion I w A g.val,h⟩ i j hij)

theorem assemble_entries (g : strictKernel I w A) : assemble I w A (entries I w A g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  rw [assemble_entry]
  by_cases hij:w j<w i
  · have hne : i≠j := fun he => (ne_of_lt hij) (congrArg w he.symm)
    simp [hij,entries,Matrix.one_apply,hne]
  · simp only [dif_neg hij,add_zero]
    exact (kernel_entry I w A g i j (le_of_not_gt hij)).symm

def entryEquiv : strictKernel I w A ≃ (PositiveEntry I w → A) where
  toFun := entries I w A
  invFun := assemble I w A
  left_inv := assemble_entries I w A
  right_inv := entries_assemble I w A

variable {A} {B : Type*} [CommRing B]

def kernelMap (f : A →+* B) : strictKernel I w A →* strictKernel I w B where
  toFun g := ⟨specialMap I w f g.val,by
    change projection I w B (specialMap I w f g.val)=1
    rw [projection_natural,g.property,map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ _ _)

theorem entries_natural (f : A →+* B) (g : strictKernel I w A) :
    entries I w B (kernelMap I w f g)=fun ij => f (entries I w A g ij) := rfl

theorem assemble_natural (f : A →+* B) (x : PositiveEntry I w → A) :
    kernelMap I w f (assemble I w A x)=assemble I w B (fun ij => f (x ij)) := by
  apply (entryEquiv I w B).injective
  change entries I w B (kernelMap I w f (assemble I w A x))=
    entries I w B (assemble I w B (fun ij => f (x ij)))
  rw [entries_natural,entries_assemble,entries_assemble]

end Feit.SpecialLinearStrictEntriesR6
