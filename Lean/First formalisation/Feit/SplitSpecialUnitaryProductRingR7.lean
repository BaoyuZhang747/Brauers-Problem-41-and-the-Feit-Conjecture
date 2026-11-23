import Feit.SplitUnitaryNaturalityR7
import Feit.SpecialLinearCorrectedGraphR6

/-! The determinant of an actual split unitary matrix is the pair
(det(g),det(g)⁻¹). Its actual determinant-one subgroup is naturally SL,
with the original matrix inclusion retained over every commutative ring. -/

noncomputable section
namespace Feit.SplitSpecialUnitaryProductRingR7
open Matrix SplitUnitaryProductRingR7
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A : Type*) [CommRing A]

theorem inverseTranspose_det (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (inverseTranspose I A g)=(GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  exact Matrix.det_transpose g.inv

theorem embedding_det (g : GeneralLinearGroup I A) :
    MulEquiv.prodUnits (GeneralLinearGroup.det (embedding I A g))=
      (GeneralLinearGroup.det g,(GeneralLinearGroup.det g)⁻¹) := by
  apply Prod.ext
  · change Units.map (RingHom.fst A A).toMonoidHom
      (GeneralLinearGroup.det (embedding I A g))=_
    exact (GeneralLinearGroup.map_det (RingHom.fst A A) (embedding I A g)).symm.trans
      (congrArg GeneralLinearGroup.det (congrArg Prod.fst (split_embedding I A g)))
  · change Units.map (RingHom.snd A A).toMonoidHom
      (GeneralLinearGroup.det (embedding I A g))=_
    exact (GeneralLinearGroup.map_det (RingHom.snd A A) (embedding I A g)).symm.trans
      ((congrArg GeneralLinearGroup.det (congrArg Prod.snd (split_embedding I A g))).trans
        (inverseTranspose_det I A g))

theorem embedding_matrix_det (g : GeneralLinearGroup I A) :
    (embedding I A g).val.det=(g.val.det,g.inv.det) :=
  Prod.ext (congrArg Units.val (congrArg Prod.fst (embedding_det I A g)))
    (congrArg Units.val (congrArg Prod.snd (embedding_det I A g)))

theorem embedding_det_eq_one_iff (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (embedding I A g)=1 ↔ GeneralLinearGroup.det g=1 := by
  have h := (MulEquiv.prodUnits (M:=A) (N:=A)).injective.eq_iff
    (a:=GeneralLinearGroup.det (embedding I A g)) (b:=1)
  rw [← h,embedding_det,map_one]
  simp

theorem equiv_det_eq_one_iff (g : unitary I A) :
    GeneralLinearGroup.det g.val=1 ↔ GeneralLinearGroup.det (equiv I A g)=1 := by
  have hg : embedding I A (equiv I A g)=g.val :=
    congrArg Subtype.val ((equiv I A).symm_apply_apply g)
  rw [← hg,embedding_det_eq_one_iff]

def special : Subgroup (unitary I A) :=
  (GeneralLinearGroup.det.comp (unitary I A).subtype).ker

theorem mem_special (g : unitary I A) :
    g ∈ special I A ↔ GeneralLinearGroup.det g.val=1 := Iff.rfl

def specialEquiv : special I A ≃* SpecialLinearGroup I A where
  toFun g := ⟨(equiv I A g.val).val,congrArg Units.val
    ((equiv_det_eq_one_iff I A g.val).mp g.property)⟩
  invFun g := ⟨(equiv I A).symm (SpecialLinearGroup.toGL g),
    (embedding_det_eq_one_iff I A (SpecialLinearGroup.toGL g)).mpr
      (SpecialLinearGroup.coeToGL_det g)⟩
  left_inv g := by
    apply Subtype.ext
    apply (equiv I A).injective
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    rfl
  right_inv g := by
    apply Subtype.ext
    exact congrArg Units.val ((equiv I A).apply_symm_apply (SpecialLinearGroup.toGL g))
  map_mul' g h := Subtype.ext
    (congrArg Units.val ((equiv I A).map_mul g.val h.val))

theorem specialEquiv_toGL (g : special I A) :
    SpecialLinearGroup.toGL (specialEquiv I A g)=equiv I A g.val := by
  apply Units.ext
  rfl

theorem specialEquiv_symm_inclusion (g : SpecialLinearGroup I A) :
    ((specialEquiv I A).symm g).val.val=embedding I A (SpecialLinearGroup.toGL g) := rfl

theorem specialEquiv_inclusion_entry (g : special I A) (i j : I) :
    g.val.val.val i j=((specialEquiv I A g).val i j,((specialEquiv I A g)⁻¹).val j i) := by
  have h := equiv_inclusion_entry I A g.val i j
  rw [← specialEquiv_toGL I A g] at h
  exact h

variable (B : Type*) [CommRing B] (f : A →+* B)

def map : special I A →* special I B where
  toFun g := ⟨SplitUnitaryNaturalityR7.map I A B f g.val,by
    change GeneralLinearGroup.det
      (GeneralLinearGroup.map (f.prodMap f) g.val.val)=1
    have hg : GeneralLinearGroup.det g.val.val=1 := g.property
    rw [GeneralLinearGroup.map_det,hg,map_one]⟩
  map_one' := Subtype.ext (map_one (SplitUnitaryNaturalityR7.map I A B f))
  map_mul' g h := Subtype.ext (map_mul (SplitUnitaryNaturalityR7.map I A B f) g.val h.val)

theorem map_inclusion (g : special I A) :
    (map I A B f g).val.val=GeneralLinearGroup.map (f.prodMap f) g.val.val := rfl

theorem specialEquiv_natural (g : special I A) :
    specialEquiv I B (map I A B f g)=SpecialLinearGroup.map f (specialEquiv I A g) := by
  apply Subtype.ext
  rfl

theorem specialEquiv_symm_natural (g : SpecialLinearGroup I A) :
    map I A B f ((specialEquiv I A).symm g)=
      (specialEquiv I B).symm (SpecialLinearGroup.map f g) := by
  apply (specialEquiv I B).injective
  rw [specialEquiv_natural,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

end Feit.SplitSpecialUnitaryProductRingR7
