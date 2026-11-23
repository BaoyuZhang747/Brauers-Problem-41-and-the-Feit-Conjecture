import Feit.StandardLinearRestrictionPairingR3

/-! Actual special-linear reindexing and character transport between standard
Fin coordinates and the original centered-string coordinates. The underlying
matrix and its GL inclusion commute literally with the existing ambient
reindexing. This is a proved coordinate adapter; it does not identify a
particular character or assume rationality or multiplicity one. -/

noncomputable section
namespace Feit.StandardLinearCharacterCoordinatesR3

section Reindex
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (R : Type*) [CommRing R] (e : I ≃ J)

/-- Reindexing preserves the actual determinant-one matrices. -/
def specialReindex : Matrix.SpecialLinearGroup I R ≃* Matrix.SpecialLinearGroup J R where
  toFun g := ⟨Matrix.reindex e e g.val, (Matrix.det_reindex_self e g.val).trans g.property⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val,
    (Matrix.det_reindex_self e.symm g.val).trans g.property⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  right_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_mul' g h := Subtype.ext ((Matrix.reindexRingEquiv R e).map_mul g.val h.val)

@[simp] theorem specialReindex_matrix (g : Matrix.SpecialLinearGroup I R) :
    (specialReindex R e g : Matrix J J R) = Matrix.reindex e e g.val := rfl

theorem toGL_specialReindex (g : Matrix.SpecialLinearGroup I R) :
    Matrix.SpecialLinearGroup.toGL (specialReindex R e g) =
      Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv
        (Matrix.SpecialLinearGroup.toGL g) := Units.ext rfl

end Reindex

open CenteredJordanSumR2
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (n : ℕ) (hsize : ∑ s, lengths s = n)

def specialEquiv : Matrix.SpecialLinearGroup (Index lengths) K ≃*
    Matrix.SpecialLinearGroup (Fin n) K :=
  specialReindex K (StandardLinearInductionR3.indexEquiv lengths n hsize)

/-- The original subgroup and standard GL inclusion form an exact square. -/
@[simp] theorem toGL_specialEquiv (g : Matrix.SpecialLinearGroup (Index lengths) K) :
    Matrix.SpecialLinearGroup.toGL (specialEquiv K lengths n hsize g) =
      StandardLinearRestrictionPairingR3.specialInclusion K lengths n hsize g := Units.ext rfl

def pullbackCharacter (χ : Irr (Matrix.SpecialLinearGroup (Fin n) K)) :
    Irr (Matrix.SpecialLinearGroup (Index lengths) K) :=
  VirtualFiberProduct.pullbackIrr (specialEquiv K lengths n hsize) χ

@[simp] theorem pullbackCharacter_apply (χ : Irr (Matrix.SpecialLinearGroup (Fin n) K))
    (g : Matrix.SpecialLinearGroup (Index lengths) K) :
    pullbackCharacter K lengths n hsize χ g = χ (specialEquiv K lengths n hsize g) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem pullbackCharacter_field (χ : Irr (Matrix.SpecialLinearGroup (Fin n) K)) :
    (pullbackCharacter K lengths n hsize χ).field = χ.field :=
  VirtualCentralizer.pullbackIrr_field _ _

/-- A literal standard restriction stays the literal original-coordinate
restriction, with no choice of a new character. -/
theorem pullbackCharacter_restriction
    (ρ : Irr (StandardLinearInductionR3.generalLinear K n))
    (χ : Irr (Matrix.SpecialLinearGroup (Fin n) K))
    (hχ : ∀ g, χ g = ρ (Matrix.SpecialLinearGroup.toGL g))
    (g : Matrix.SpecialLinearGroup (Index lengths) K) :
    pullbackCharacter K lengths n hsize χ g =
      ρ (StandardLinearRestrictionPairingR3.specialInclusion K lengths n hsize g) := by
  rw [pullbackCharacter_apply, hχ, toGL_specialEquiv]

end Feit.StandardLinearCharacterCoordinatesR3
