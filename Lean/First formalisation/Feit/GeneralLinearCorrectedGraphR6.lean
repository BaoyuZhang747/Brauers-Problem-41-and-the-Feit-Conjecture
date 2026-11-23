import Feit.GeneralLinearCocharacterPointsR6
import Feit.MatrixPermutationConjugationR3
import Feit.MatrixGraphFrobeniusR3

/-! Literal inverse transpose followed by an actual permutation conjugation,
over every commutative coefficient ring. A permutation reversing the integer
weights fixes the actual cocharacter and preserves its universal centralizer.
No algebraic Levi or source orbit-pair realization is assumed here. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCorrectedGraphR6
open Matrix GeneralLinearWeightCentralizerR6 GeneralLinearCocharacterPointsR6

variable (I : Type*) [Fintype I] [DecidableEq I] (A : Type*) [CommRing A]

def inverseTransposeUnit (g : GeneralLinearGroup I A) : GeneralLinearGroup I A where
  val := g.inv.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul,g.val_inv,Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul,g.inv_val,Matrix.transpose_one]

def inverseTranspose : MulAut (GeneralLinearGroup I A) where
  toFun := inverseTransposeUnit I A
  invFun := inverseTransposeUnit I A
  left_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val
  right_inv g := by apply Units.ext; exact Matrix.transpose_transpose g.val
  map_mul' g h := by apply Units.ext; exact Matrix.transpose_mul h.inv g.inv

def corrected (e : Equiv.Perm I) : MulAut (GeneralLinearGroup I A) :=
  (inverseTranspose I A).trans (Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv)

theorem corrected_entry (e : Equiv.Perm I) (g : GeneralLinearGroup I A) (i j : I) :
    (corrected I A e g).val i j=g.inv (e.symm j) (e.symm i) := rfl

theorem corrected_conjugation (e : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    corrected I A e g=MatrixPermutationConjugationR3.permutationUnit A e *
      inverseTranspose I A g * (MatrixPermutationConjugationR3.permutationUnit A e)⁻¹ :=
  MatrixPermutationConjugationR3.reindex_units_eq_conjugation A e _

theorem corrected_determinant (e : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.det (corrected I A e g)=(GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (Matrix.reindex e e g.inv.transpose).det=g.inv.det
  rw [Matrix.det_reindex_self,Matrix.det_transpose]

theorem corrected_natural (B : Type*) [CommRing B] (f : A →+* B)
    (e : Equiv.Perm I) (g : GeneralLinearGroup I A) :
    GeneralLinearGroup.map f (corrected I A e g)=
      corrected I B e (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rfl

variable (w : I → ℤ) (e : Equiv.Perm I) (hw : ∀i,w (e i) = -w i)
include hw

theorem reverse_symm (i : I) : w (e.symm i) = -w i := by
  have h := hw (e.symm i)
  simpa using congrArg Neg.neg h.symm

theorem weights_sum : ∑i,w i=0 := by
  have h : (∑i,w i)= -(∑i,w i) := by
    calc
      (∑i,w i) = ∑i,w (e i) := (Equiv.sum_comp e w).symm
      _ = -(∑i,w i) := by simp only [hw,Finset.sum_neg_distrib]
  omega

theorem corrected_point (t : Aˣ) :
    corrected I A e (pointCocharacter I w A t)=pointCocharacter I w A t := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal (fun k => (((t^w k)⁻¹ : Aˣ):A))) (e.symm j) (e.symm i)=
    (Matrix.diagonal (fun k => ((t^w k:Aˣ):A))) i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,reverse_symm I w e hw,zpow_neg,inv_inv]
  · have hji : e.symm j ≠ e.symm i := fun h => hij (e.symm.injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hji,Matrix.diagonal_apply_ne _ hij]

theorem corrected_coordinates :
    corrected I (LaurentPolynomial A) e (coordinates I w A)=coordinates I w A := by
  rw [← point_variable]
  exact corrected_point I (LaurentPolynomial A) w e hw _

theorem corrected_mem (g : GeneralLinearGroup I A) :
    corrected I A e g∈centralizer I w A ↔ g∈centralizer I w A := by
  constructor
  · intro hg
    apply (centralizer I w A).inv_mem_iff.mp
    apply (mem_centralizer I w A g⁻¹).mpr
    intro i j hij
    change g.inv i j=0
    have hh : w (e j)≠w (e i) := by simpa only [hw,neg_inj,ne_eq,eq_comm] using hij
    have h := (mem_centralizer I w A _).mp hg (e j) (e i) hh
    simpa only [corrected_entry,Equiv.symm_apply_apply] using h
  · intro hg
    apply (mem_centralizer I w A _).mpr
    intro i j hij
    have hh : w (e.symm j)≠w (e.symm i) := by
      simpa only [reverse_symm I w e hw,neg_inj,ne_eq,eq_comm] using hij
    exact (mem_centralizer I w A g⁻¹).mp ((centralizer I w A).inv_mem hg) _ _ hh

def centralizerAction : MulAut (centralizer I w A) where
  toFun g := ⟨corrected I A e g.val,(corrected_mem I A w e hw _).mpr g.property⟩
  invFun g := ⟨(corrected I A e).symm g.val,(corrected_mem I A w e hw _).mp (by
    simpa only [MulEquiv.apply_symm_apply] using g.property)⟩
  left_inv g := Subtype.ext ((corrected I A e).symm_apply_apply g.val)
  right_inv g := Subtype.ext ((corrected I A e).apply_symm_apply g.val)
  map_mul' g h := Subtype.ext ((corrected I A e).map_mul g.val h.val)

theorem centralizerAction_val (g : centralizer I w A) :
    (centralizerAction I A w e hw g).val=corrected I A e g.val := rfl

omit hw in
theorem inverseTranspose_field (K : Type*) [Field K] :
    inverseTranspose I K=MatrixGraphFrobeniusR3.inverseTranspose := rfl

end Feit.GeneralLinearCorrectedGraphR6
