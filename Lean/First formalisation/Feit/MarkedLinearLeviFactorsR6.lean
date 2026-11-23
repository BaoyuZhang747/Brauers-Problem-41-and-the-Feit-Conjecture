import Feit.MarkedLinearParabolicGeometryR6

/-! The actual three diagonal factors of the marked linear Levi. All maps
retain the original coordinates; the middle factor is allowed to have size zero. -/

noncomputable section
namespace Feit.MarkedLinearLeviFactorsR6
open Matrix MarkedLinearParabolicGeometryR6

variable (K : Type*) [Field K] (l v : ℕ)

abbrev Factors := (Matrix (Fin l) (Fin l) K)ˣ ×
  ((Matrix (Fin v) (Fin v) K)ˣ × (Matrix (Fin l) (Fin l) K)ˣ)

def assemble (A : Matrix (Fin l) (Fin l) K) (B : Matrix (Fin v) (Fin v) K)
    (C : Matrix (Fin l) (Fin l) K) : Matrix (Index l v) (Index l v) K :=
  Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 C)

theorem assemble_one : assemble K l v 1 1 1=1 := by
  simp only [assemble,Matrix.fromBlocks_one]

theorem assemble_mul (A A' : Matrix (Fin l) (Fin l) K)
    (B B' : Matrix (Fin v) (Fin v) K) (C C' : Matrix (Fin l) (Fin l) K) :
    assemble K l v A B C * assemble K l v A' B' C'=
      assemble K l v (A*A') (B*B') (C*C') := by
  simp [assemble,Matrix.fromBlocks_multiply]

def firstMatrix (A : Matrix (Index l v) (Index l v) K) : Matrix (Fin l) (Fin l) K :=
  A.submatrix Sum.inl Sum.inl
def middleMatrix (A : Matrix (Index l v) (Index l v) K) : Matrix (Fin v) (Fin v) K :=
  A.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)
def lastMatrix (A : Matrix (Index l v) (Index l v) K) : Matrix (Fin l) (Fin l) K :=
  A.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr)

@[simp] theorem first_assemble (A : Matrix (Fin l) (Fin l) K)
    (B : Matrix (Fin v) (Fin v) K) (C : Matrix (Fin l) (Fin l) K) :
    firstMatrix K l v (assemble K l v A B C)=A := rfl
@[simp] theorem middle_assemble (A : Matrix (Fin l) (Fin l) K)
    (B : Matrix (Fin v) (Fin v) K) (C : Matrix (Fin l) (Fin l) K) :
    middleMatrix K l v (assemble K l v A B C)=B := rfl
@[simp] theorem last_assemble (A : Matrix (Fin l) (Fin l) K)
    (B : Matrix (Fin v) (Fin v) K) (C : Matrix (Fin l) (Fin l) K) :
    lastMatrix K l v (assemble K l v A B C)=C := rfl

theorem reconstruct (g : levi K l v) :
    assemble K l v (firstMatrix K l v g.val.val) (middleMatrix K l v g.val.val)
      (lastMatrix K l v g.val.val)=g.val.val := by
  have hg := (mem_levi_iff K l v g.val).mp g.property
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | rfl | (symm; exact hg _ _ (by simp))

def firstHom : levi K l v →* Matrix (Fin l) (Fin l) K where
  toFun g := firstMatrix K l v g.val.val
  map_one' := by ext i j; simp [firstMatrix,Matrix.one_apply]
  map_mul' g h := by
    change firstMatrix K l v (g.val.val*h.val.val)=_
    rw [← reconstruct K l v g,← reconstruct K l v h,assemble_mul]
    rfl

def middleHom : levi K l v →* Matrix (Fin v) (Fin v) K where
  toFun g := middleMatrix K l v g.val.val
  map_one' := by ext i j; simp [middleMatrix,Matrix.one_apply]
  map_mul' g h := by
    change middleMatrix K l v (g.val.val*h.val.val)=_
    rw [← reconstruct K l v g,← reconstruct K l v h,assemble_mul]
    rfl

def lastHom : levi K l v →* Matrix (Fin l) (Fin l) K where
  toFun g := lastMatrix K l v g.val.val
  map_one' := by ext i j; simp [lastMatrix,Matrix.one_apply]
  map_mul' g h := by
    change lastMatrix K l v (g.val.val*h.val.val)=_
    rw [← reconstruct K l v g,← reconstruct K l v h,assemble_mul]
    rfl

def factorsHom : levi K l v →* Factors K l v :=
  (firstHom K l v).toHomUnits.prod
    ((middleHom K l v).toHomUnits.prod (lastHom K l v).toHomUnits)

def assembleUnit (g : Factors K l v) : ambient K l v where
  val := assemble K l v g.1.val g.2.1.val g.2.2.val
  inv := assemble K l v g.1.inv g.2.1.inv g.2.2.inv
  val_inv := by rw [assemble_mul]; simpa only [Units.val_inv] using assemble_one K l v
  inv_val := by rw [assemble_mul]; simpa only [Units.inv_val] using assemble_one K l v

theorem assembleUnit_mem (g : Factors K l v) : assembleUnit K l v g ∈ levi K l v := by
  apply (mem_levi_iff K l v _).mpr
  intro i j hij
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals first | (exfalso; exact hij rfl) | rfl

def assembleHom : Factors K l v →* levi K l v where
  toFun g := ⟨assembleUnit K l v g,assembleUnit_mem K l v g⟩
  map_one' := by apply Subtype.ext; apply Units.ext; exact assemble_one K l v
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    exact (assemble_mul K l v _ _ _ _ _ _).symm

theorem assemble_factors (g : levi K l v) : assembleHom K l v (factorsHom K l v g)=g := by
  apply Subtype.ext
  apply Units.ext
  exact reconstruct K l v g

theorem factors_assemble (g : Factors K l v) : factorsHom K l v (assembleHom K l v g)=g := by
  apply Prod.ext
  · apply Units.ext; rfl
  · apply Prod.ext <;> apply Units.ext <;> rfl

def leviEquiv : levi K l v ≃* Factors K l v where
  toFun := factorsHom K l v
  invFun := assembleHom K l v
  left_inv := assemble_factors K l v
  right_inv := factors_assemble K l v
  map_mul' := map_mul (factorsHom K l v)

@[simp] theorem leviEquiv_first (g : levi K l v) (i j : Fin l) :
    (leviEquiv K l v g).1.val i j=g.val.val (.inl i) (.inl j) := rfl
@[simp] theorem leviEquiv_middle (g : levi K l v) (i j : Fin v) :
    (leviEquiv K l v g).2.1.val i j=g.val.val (.inr (.inl i)) (.inr (.inl j)) := rfl
@[simp] theorem leviEquiv_last (g : levi K l v) (i j : Fin l) :
    (leviEquiv K l v g).2.2.val i j=g.val.val (.inr (.inr i)) (.inr (.inr j)) := rfl
@[simp] theorem leviEquiv_symm_val (g : Factors K l v) :
    ((leviEquiv K l v).symm g).val.val=assemble K l v g.1.val g.2.1.val g.2.2.val := rfl

end Feit.MarkedLinearLeviFactorsR6
