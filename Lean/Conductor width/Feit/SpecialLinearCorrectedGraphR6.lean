import Feit.GeneralLinearCorrectedGraphR6
import Feit.SpecialLinearLaurentCentralizerR6

/-! The corrected graph map on actual determinant-one matrices, with its
literal inclusion square, fixed balanced Laurent matrix, and centralizer
automorphism. All statements hold over every commutative coefficient ring. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCorrectedGraphR6
open Matrix GeneralLinearCorrectedGraphR6 SpecialLinearWeightBlocksR6

variable (I : Type*) [Fintype I] [DecidableEq I] (A : Type*) [CommRing A]

def inverseTransposeValue (g : SpecialLinearGroup I A) : SpecialLinearGroup I A :=
  (g⁻¹).transpose

theorem inverseTransposeValue_toGL (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (inverseTransposeValue I A g)=
      GeneralLinearCorrectedGraphR6.inverseTranspose I A (SpecialLinearGroup.toGL g) := by
  apply Units.ext
  rfl

def inverseTranspose : MulAut (SpecialLinearGroup I A) where
  toFun := inverseTransposeValue I A
  invFun := inverseTransposeValue I A
  left_inv g := by
    apply SpecialLinearGroup.toGL_injective
    rw [inverseTransposeValue_toGL,inverseTransposeValue_toGL]
    exact (GeneralLinearCorrectedGraphR6.inverseTranspose I A).left_inv
      (SpecialLinearGroup.toGL g)
  right_inv g := by
    apply SpecialLinearGroup.toGL_injective
    rw [inverseTransposeValue_toGL,inverseTransposeValue_toGL]
    exact (GeneralLinearCorrectedGraphR6.inverseTranspose I A).right_inv
      (SpecialLinearGroup.toGL g)
  map_mul' g h := by
    apply SpecialLinearGroup.toGL_injective
    rw [inverseTransposeValue_toGL,map_mul,map_mul,map_mul,
      inverseTransposeValue_toGL,inverseTransposeValue_toGL]

def reindex (e : Equiv.Perm I) : MulAut (SpecialLinearGroup I A) where
  toFun g := ⟨Matrix.reindex e e g.val,(Matrix.det_reindex_self e g.val).trans g.property⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val,
    (Matrix.det_reindex_self e.symm g.val).trans g.property⟩
  left_inv g := by apply Subtype.ext; ext i j; simp [Matrix.reindex_apply]
  right_inv g := by apply Subtype.ext; ext i j; simp [Matrix.reindex_apply]
  map_mul' g h := by
    apply Subtype.ext
    exact (Matrix.reindexRingEquiv A e).map_mul g.val h.val

def corrected (e : Equiv.Perm I) : MulAut (SpecialLinearGroup I A) :=
  (inverseTranspose I A).trans (reindex I A e)

theorem corrected_toGL (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (corrected I A e g)=
      GeneralLinearCorrectedGraphR6.corrected I A e (SpecialLinearGroup.toGL g) := by
  apply Units.ext
  rfl

theorem corrected_natural (B : Type*) [CommRing B] (f : A →+* B)
    (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f (corrected I A e g)=
      corrected I B e (SpecialLinearGroup.map f g) := by
  apply SpecialLinearGroup.toGL_injective
  have hs (u : SpecialLinearGroup I A) :
      SpecialLinearGroup.toGL (SpecialLinearGroup.map f u)=
        GeneralLinearGroup.map f (SpecialLinearGroup.toGL u) := Units.ext rfl
  rw [hs,corrected_toGL,corrected_toGL,hs]
  exact GeneralLinearCorrectedGraphR6.corrected_natural I A B f e _

variable (w : I → ℤ) (e : Equiv.Perm I) (hw : ∀i,w (e i) = -w i)
include hw

theorem corrected_coordinates (hzero : ∑i,w i=0) :
    corrected I (LaurentPolynomial A) e
      (SpecialLinearLaurentCentralizerR6.coordinates I w A hzero)=
        SpecialLinearLaurentCentralizerR6.coordinates I w A hzero := by
  apply SpecialLinearGroup.toGL_injective
  rw [corrected_toGL,SpecialLinearLaurentCentralizerR6.coordinates_toGL]
  exact GeneralLinearCorrectedGraphR6.corrected_coordinates I A w e hw

theorem corrected_mem (g : SpecialLinearGroup I A) :
    corrected I A e g∈specialCentralizer I w A ↔ g∈specialCentralizer I w A := by
  change SpecialLinearGroup.toGL (corrected I A e g)∈
    GeneralLinearWeightCentralizerR6.centralizer I w A ↔ _
  rw [corrected_toGL]
  exact GeneralLinearCorrectedGraphR6.corrected_mem I A w e hw (SpecialLinearGroup.toGL g)

def centralizerAction : MulAut (specialCentralizer I w A) where
  toFun g := ⟨corrected I A e g.val,(corrected_mem I A w e hw _).mpr g.property⟩
  invFun g := ⟨(corrected I A e).symm g.val,(corrected_mem I A w e hw _).mp (by
    simpa only [MulEquiv.apply_symm_apply] using g.property)⟩
  left_inv g := Subtype.ext ((corrected I A e).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((corrected I A e).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext ((corrected I A e).map_mul g.val h.val)

theorem centralizerAction_toGL (g : specialCentralizer I w A) :
    SpecialLinearGroup.toGL (centralizerAction I A w e hw g).val=
      GeneralLinearCorrectedGraphR6.corrected I A e (SpecialLinearGroup.toGL g.val) :=
  corrected_toGL I A e g.val

end Feit.SpecialLinearCorrectedGraphR6
