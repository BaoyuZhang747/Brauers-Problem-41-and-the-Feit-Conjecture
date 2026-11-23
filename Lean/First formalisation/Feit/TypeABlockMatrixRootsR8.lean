import Feit.TypeABlockRootDatumR8
import Feit.SpecialLinearWeightBlocksR6

/-! Actual diagonal matrices and elementary root subgroups in the SAME
equal-weight special-linear centralizer, over every commutative ring.
Conjugation uses the literal root character of the constructed lattice.
This is a matrix realization, not an assumed root-space classification. -/
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeABlockMatrixRootsR8
open TypeADiagonalLatticesR8 TypeABlockRootDatumR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A : Type*) [CommRing A]

def diagonal (t : DiagonalSL I Aˣ) : SpecialLinearGroup I A :=
  ⟨Matrix.diagonal (fun i=>(t.val i:A)),by
    rw [Matrix.det_diagonal]
    have h : (∏i,t.val i)=1 := t.property
    exact (map_prod (Units.coeHom A) (fun i=>t.val i) Finset.univ).symm.trans
      (congrArg Units.val h)⟩

@[simp] theorem diagonal_val (t : DiagonalSL I Aˣ) :
    (diagonal I A t).val=Matrix.diagonal (fun i=>(t.val i:A)) := rfl

def rootHom (i j : I) (hij : i≠j) : Multiplicative A→*SpecialLinearGroup I A where
  toFun x := SpecialLinearGroup.transvection hij x.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero hij
  map_mul' x y := by
    apply Subtype.ext
    exact (Matrix.transvection_mul_transvection_same i j hij x.toAdd y.toAdd).symm

theorem rootHom_injective (i j : I) (hij : i≠j) :
    Function.Injective (rootHom I A i j hij) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  have he := congrArg (fun g : SpecialLinearGroup I A=>g.val i j) h
  simpa [rootHom,SpecialLinearGroup.transvection,Matrix.transvection,Matrix.one_apply,hij] using he

theorem diagonal_mem (w : I→ℤ) (t : DiagonalSL I Aˣ) :
    diagonal I A t∈SpecialLinearWeightBlocksR6.specialCentralizer I w A := by
  apply (SpecialLinearWeightBlocksR6.mem_specialCentralizer I w A _).mpr
  intro i j h
  have hij : i≠j := fun he=>h (congrArg w he)
  simp [diagonal,Matrix.diagonal_apply,hij]

theorem rootHom_mem (w : I→ℤ) (a : BlockRoot I w) (x : Multiplicative A) :
    rootHom I A a.val.1 a.val.2 a.property.1 x∈
      SpecialLinearWeightBlocksR6.specialCentralizer I w A := by
  apply (SpecialLinearWeightBlocksR6.mem_specialCentralizer I w A _).mpr
  intro k l hkl
  have hne : k≠l := fun h=>hkl (congrArg w h)
  have hn : ¬(a.val.1=k ∧ a.val.2=l) := by
    rintro ⟨rfl,rfl⟩
    exact hkl a.property.2
  simp [rootHom,SpecialLinearGroup.transvection,Matrix.transvection,
    Matrix.one_apply,Matrix.single_apply,hne,hn]

theorem diagonal_root_commute (t : DiagonalSL I Aˣ) (i j : I) (hij : i≠j) (x : A) :
    diagonal I A t*rootHom I A i j hij (Multiplicative.ofAdd x)=
      rootHom I A i j hij (Multiplicative.ofAdd (((t.val i/t.val j:Aˣ):A)*x))*
        diagonal I A t := by
  apply Subtype.ext
  change Matrix.diagonal (fun k=>(t.val k:A))*(1+Matrix.single i j x)=
    (1+Matrix.single i j (((t.val i/t.val j:Aˣ):A)*x))*
      Matrix.diagonal (fun k=>(t.val k:A))
  rw [Matrix.mul_add,Matrix.add_mul,mul_one,one_mul]
  congr 1
  ext k l
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hk : k=i
  · subst k
    by_cases hl : l=j
    · subst l
      simp only [Matrix.single_apply_same]
      have hu : ((t.val i/t.val j:Aˣ):A)*(t.val j:A)=(t.val i:A) :=
        congrArg Units.val (div_mul_cancel (t.val i) (t.val j))
      calc
        _=(((t.val i/t.val j:Aˣ):A)*(t.val j:A))*x := by rw [hu]
        _=_ := by ring
    · simp [Matrix.single_apply,hl,Ne.symm hl]
  · simp [Matrix.single_apply,hk,Ne.symm hk]

theorem diagonal_conjugates_root (t : DiagonalSL I Aˣ) (i j : I) (hij : i≠j) (x : A) :
    diagonal I A t*rootHom I A i j hij (Multiplicative.ofAdd x)*(diagonal I A t)⁻¹=
      rootHom I A i j hij (Multiplicative.ofAdd
        (((Additive.toMul (evaluate I Aˣ t (root I i j)) : Aˣ):A)*x)) := by
  have he : Additive.toMul (evaluate I Aˣ t (root I i j))=t.val i/t.val j := by
    simp [root,evaluate_class,zpow_sub,Finset.prod_div_distrib,Pi.single_apply]
  rw [he,diagonal_root_commute,mul_inv_cancel_right]

theorem coroot_diagonal_mem (w : I→ℤ) (a : BlockRoot I w) (t : Aˣ) :
    diagonal I A (parameter I Aˣ (blockCoroot I w a) t)∈
      SpecialLinearWeightBlocksR6.specialCentralizer I w A :=
  diagonal_mem I A w _

theorem coroot_root_evaluation (w : I→ℤ) (a : BlockRoot I w) (t : Aˣ) :
    Additive.toMul (evaluate I Aˣ (parameter I Aˣ (blockCoroot I w a) t)
      (blockRoot I w a))=t^2 := by
  rw [evaluate_parameter,block_pairing]
  norm_cast

end Feit.TypeABlockMatrixRootsR8
