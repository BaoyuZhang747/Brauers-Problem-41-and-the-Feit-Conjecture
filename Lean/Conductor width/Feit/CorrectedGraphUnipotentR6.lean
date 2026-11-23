import Feit.SpecialLinearCorrectedGraphR6
import Feit.WeightedUnipotentSubgroupsR2

/-! The actual corrected graph action and actual centralizer corrections
preserve every positive weighted matrix-unit subgroup, including its literal
SL comap. Identification with a geometric parabolic radical remains separate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CorrectedGraphUnipotentR6
open Matrix WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2
open GeneralLinearWeightCentralizerR6

variable (I K : Type*) [Fintype I] [DecidableEq I] [Field K]
  (w : I → ℤ) (e : Equiv.Perm I) (hw : ∀i,w (e i) = -w i)
include hw

theorem transpose_reindex_mem (a : ℤ) (X : Matrix I I K) :
    Matrix.reindex e e X.transpose∈filtration K w a ↔ X∈filtration K w a := by
  constructor
  · intro h i j hij
    have hh : w (e j)-w (e i)<a := by simpa only [hw,neg_sub_neg] using hij
    have he := h (e j) (e i) hh
    simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.transpose_apply,
      Equiv.symm_apply_apply] using he
  · intro h i j hij
    have hh : w (e.symm j)-w (e.symm i)<a := by
      simpa only [GeneralLinearCorrectedGraphR6.reverse_symm I w e hw,neg_sub_neg] using hij
    exact h (e.symm j) (e.symm i) hh

omit hw in
theorem corrected_sub_one (u : GeneralLinearGroup I K) :
    (GeneralLinearCorrectedGraphR6.corrected I K e u).val-1=
      Matrix.reindex e e (u.inv-1).transpose := by
  change (Matrix.reindexRingEquiv K e) u.inv.transpose-1=
    (Matrix.reindexRingEquiv K e) (u.inv-1).transpose
  rw [Matrix.transpose_sub,Matrix.transpose_one,map_sub,map_one]

theorem corrected_mem (a : ℤ) (ha : 0<a) (u : GeneralLinearGroup I K) :
    GeneralLinearCorrectedGraphR6.corrected I K e u∈unitSubgroup K w a ha ↔
      u∈unitSubgroup K w a ha := by
  rw [mem_unitSubgroup,corrected_sub_one,transpose_reindex_mem I K w e hw]
  change u⁻¹∈unitSubgroup K w a ha ↔ u∈unitSubgroup K w a ha
  exact (unitSubgroup K w a ha).inv_mem_iff

def graphAction (a : ℤ) (ha : 0<a) : MulAut (unitSubgroup K w a ha) where
  toFun u := ⟨GeneralLinearCorrectedGraphR6.corrected I K e u.val,
    (corrected_mem I K w e hw a ha _).mpr u.property⟩
  invFun u := ⟨(GeneralLinearCorrectedGraphR6.corrected I K e).symm u.val,
    (corrected_mem I K w e hw a ha _).mp (by
      simpa only [MulEquiv.apply_symm_apply] using u.property)⟩
  left_inv u := Subtype.ext ((GeneralLinearCorrectedGraphR6.corrected I K e).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((GeneralLinearCorrectedGraphR6.corrected I K e).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext (map_mul _ u.val v.val)

theorem graphAction_val (a : ℤ) (ha : 0<a) (u : unitSubgroup K w a ha) :
    (graphAction I K w e hw a ha u).val=
      GeneralLinearCorrectedGraphR6.corrected I K e u.val := rfl

theorem corrected_mem_SL (a : ℤ) (ha : 0<a) (u : SpecialLinearGroup I K) :
    SpecialLinearCorrectedGraphR6.corrected I K e u∈
      (unitSubgroup K w a ha).comap SpecialLinearGroup.toGL ↔
        u∈(unitSubgroup K w a ha).comap SpecialLinearGroup.toGL := by
  change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected I K e u)∈
    unitSubgroup K w a ha ↔ _
  rw [SpecialLinearCorrectedGraphR6.corrected_toGL]
  exact corrected_mem I K w e hw a ha _

omit hw in
theorem centralizer_conjugates_filtration (a : ℤ) (c : centralizer I w K)
    (X : Matrix I I K) (hX : X∈filtration K w a) :
    c.val.val*X*c.val.inv∈filtration K w a := by
  have hc : c.val.val∈filtration K w 0 := by
    intro i j hij
    exact (mem_centralizer I w K c.val).mp c.property i j (by omega)
  have hi : c.val.inv∈filtration K w 0 := by
    intro i j hij
    exact (mem_centralizer I w K c.val⁻¹).mp
      ((centralizer I w K).inv_mem c.property) i j (by omega)
  have h := mul_mem_filtration w (0+a) 0 (c.val.val*X) c.val.inv
    (mul_mem_filtration w 0 a c.val.val X hc hX) hi
  simpa only [zero_add,add_zero] using h

omit hw in
theorem centralizer_conjugates_unipotent (a : ℤ) (ha : 0<a)
    (c : centralizer I w K) (u : GeneralLinearGroup I K)
    (hu : u∈unitSubgroup K w a ha) :
    c.val*u*c.val⁻¹∈unitSubgroup K w a ha := by
  rw [mem_unitSubgroup]
  have h := centralizer_conjugates_filtration I K w a c (u.val-1) hu
  have he : (c.val*u*c.val⁻¹).val-1=c.val.val*(u.val-1)*c.val.inv := by
    change c.val.val*u.val*c.val.inv-1=c.val.val*(u.val-1)*c.val.inv
    simp only [mul_sub,sub_mul,mul_one]
    rw [c.val.val_inv]
  rw [he]
  exact h

theorem inner_corrected_unipotent (a : ℤ) (ha : 0<a)
    (c : centralizer I w K) (u : GeneralLinearGroup I K)
    (hu : u∈unitSubgroup K w a ha) :
    c.val*GeneralLinearCorrectedGraphR6.corrected I K e u*c.val⁻¹∈
      unitSubgroup K w a ha :=
  centralizer_conjugates_unipotent I K w a ha c _
    ((corrected_mem I K w e hw a ha u).mpr hu)

end Feit.CorrectedGraphUnipotentR6
