import Feit.GeneralLinearWeightCentralizerR6
import Feit.WeightedZeroGradeBlocksR3

/-! The literal universal Laurent centralizer is the product of the general
linear groups on its equal-weight fibers, over every commutative ring.
The equivalence reads and inserts the original matrix entries and commutes
with every coefficient-ring map. No connectedness or Levi assertion is made. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearWeightBlocksR6
open Matrix GeneralLinearWeightCentralizerR6
open WeightedZeroGradeBlocksR3 (Weight Fiber indexEquiv)

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
variable (A : Type*) [CommRing A]

abbrev Factors := ∀ a : Weight w, GeneralLinearGroup (Fiber w a) A

/-- Literal equal-weight block insertion in the original index set. -/
def blockRingHom : (∀ a : Weight w, Matrix (Fiber w a) (Fiber w a) A) →+*
    Matrix I I A :=
  (Matrix.reindexAlgEquiv A A (indexEquiv w)).toRingHom.comp
    (Matrix.blockDiagonal'RingHom (Fiber w) A)

theorem blockRingHom_reindex
    (B : ∀ a : Weight w, Matrix (Fiber w a) (Fiber w a) A)
    (i j : Σ a : Weight w, Fiber w a) :
    blockRingHom I w A B (indexEquiv w i) (indexEquiv w j)=
      Matrix.blockDiagonal' B i j := by
  simp [blockRingHom,Matrix.reindex_apply]

theorem blockRingHom_fiber
    (B : ∀ a : Weight w, Matrix (Fiber w a) (Fiber w a) A)
    (a : Weight w) (i j : Fiber w a) :
    blockRingHom I w A B i.val j.val=B a i j := by
  change blockRingHom I w A B (indexEquiv w ⟨a,i⟩) (indexEquiv w ⟨a,j⟩)=_
  rw [blockRingHom_reindex,Matrix.blockDiagonal'_apply_eq]

def extract (M : Matrix I I A) (a : Weight w) : Matrix (Fiber w a) (Fiber w a) A :=
  fun i j => M i.val j.val

theorem extract_blockRingHom
    (B : ∀ a : Weight w, Matrix (Fiber w a) (Fiber w a) A) :
    extract I w A (blockRingHom I w A B)=B := by
  funext a i j
  exact blockRingHom_fiber I w A B a i j

theorem reconstruct (g : centralizer I w A) :
    blockRingHom I w A (extract I w A g.val.val)=g.val.val := by
  ext i j
  obtain ⟨⟨a,i⟩,rfl⟩ := (indexEquiv w).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (indexEquiv w).surjective j
  rw [blockRingHom_reindex]
  by_cases hab : a=b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    symm
    apply (mem_centralizer I w A g.val).mp g.property
    intro h
    apply hab
    apply Subtype.ext
    exact i.property.symm.trans (h.trans j.property)

def blockHom (a : Weight w) : centralizer I w A →*
    Matrix (Fiber w a) (Fiber w a) A where
  toFun g := extract I w A g.val.val a
  map_one' := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [extract]
    · have hv : i.val≠j.val := fun he => hij (Subtype.ext he)
      simp [extract,Matrix.one_apply,hij,hv]
  map_mul' g h := by
    change extract I w A (g.val.val*h.val.val) a=_
    rw [← reconstruct I w A g,← reconstruct I w A h,← map_mul]
    simp only [extract_blockRingHom,Pi.mul_apply]

def factorsHom : centralizer I w A →* Factors I w A where
  toFun g a := (blockHom I w A a).toHomUnits g
  map_one' := by funext a; exact map_one _
  map_mul' g h := by funext a; exact map_mul _ g h

def assembleUnit (B : Factors I w A) : GeneralLinearGroup I A where
  val := blockRingHom I w A (fun a => (B a).val)
  inv := blockRingHom I w A (fun a => (B a).inv)
  val_inv := by
    change blockRingHom I w A (fun a => (B a).val) *
      blockRingHom I w A (fun a => (B a).inv)=1
    rw [← map_mul]
    change blockRingHom I w A (fun a => (B a).val*(B a).inv)=1
    simp only [Units.val_inv]
    exact map_one _
  inv_val := by
    change blockRingHom I w A (fun a => (B a).inv) *
      blockRingHom I w A (fun a => (B a).val)=1
    rw [← map_mul]
    change blockRingHom I w A (fun a => (B a).inv*(B a).val)=1
    simp only [Units.inv_val]
    exact map_one _

theorem assemble_mem (B : Factors I w A) : assembleUnit I w A B∈centralizer I w A := by
  apply (mem_centralizer I w A _).mpr
  intro i j hij
  obtain ⟨⟨a,i⟩,rfl⟩ := (indexEquiv w).surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := (indexEquiv w).surjective j
  change blockRingHom I w A (fun a => (B a).val) (indexEquiv w ⟨a,i⟩)
    (indexEquiv w ⟨b,j⟩)=0
  rw [blockRingHom_reindex]
  apply Matrix.blockDiagonal'_apply_ne
  intro hab
  subst b
  exact hij (i.property.trans j.property.symm)

def assembleHom : Factors I w A →* centralizer I w A where
  toFun B := ⟨assembleUnit I w A B,assemble_mem I w A B⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact map_one (blockRingHom I w A)
  map_mul' B C := by
    apply Subtype.ext
    apply Units.ext
    exact map_mul (blockRingHom I w A) _ _

theorem assemble_factors (g : centralizer I w A) :
    assembleHom I w A (factorsHom I w A g)=g := by
  apply Subtype.ext
  apply Units.ext
  exact reconstruct I w A g

theorem factors_assemble (B : Factors I w A) :
    factorsHom I w A (assembleHom I w A B)=B := by
  funext a
  apply Units.ext
  ext i j
  exact blockRingHom_fiber I w A (fun a => (B a).val) a i j

/-- Natural product of actual block GL groups, including empty total index. -/
def centralizerEquiv : centralizer I w A ≃* Factors I w A where
  toFun := factorsHom I w A
  invFun := assembleHom I w A
  left_inv := assemble_factors I w A
  right_inv := factors_assemble I w A
  map_mul' := map_mul (factorsHom I w A)

theorem centralizerEquiv_entry (g : centralizer I w A)
    (a : Weight w) (i j : Fiber w a) :
    (centralizerEquiv I w A g a).val i j=g.val.val i.val j.val := rfl

variable {A} {B : Type*} [CommRing B]

def factorsMap (f : A →+* B) : Factors I w A →* Factors I w B where
  toFun g a := GeneralLinearGroup.map f (g a)
  map_one' := by funext a; exact map_one _
  map_mul' g h := by funext a; exact map_mul _ _ _

theorem centralizerEquiv_natural (f : A →+* B) (g : centralizer I w A) :
    centralizerEquiv I w B (GeneralLinearWeightCentralizerR6.map I w f g)=
      factorsMap I w f (centralizerEquiv I w A g) := by
  funext a
  apply Units.ext
  rfl

theorem assembleHom_natural (f : A →+* B) (g : Factors I w A) :
    GeneralLinearWeightCentralizerR6.map I w f (assembleHom I w A g)=
      assembleHom I w B (factorsMap I w f g) := by
  apply (centralizerEquiv I w B).injective
  rw [centralizerEquiv_natural]
  change factorsMap I w f (factorsHom I w A (assembleHom I w A g))=
    factorsHom I w B (assembleHom I w B (factorsMap I w f g))
  rw [factors_assemble,factors_assemble]

end Feit.GeneralLinearWeightBlocksR6
