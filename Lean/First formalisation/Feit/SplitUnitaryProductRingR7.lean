import Feit.GeneralLinearCorrectedGraphR6
import Feit.LangFixedTransporterR3
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Group.Prod

/-! The literal swap-dagger unitary group over A × A is GL over A.
The construction and Gram equation hold for every commutative ring,
including nonreduced rings and the zero ring. No field splitting is assumed. -/

noncomputable section
namespace Feit.SplitUnitaryProductRingR7
open Matrix
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (A : Type*) [CommRing A]

def matrixEquiv : Matrix I I (A × A) ≃+* (Matrix I I A × Matrix I I A) where
  toFun := (RingHom.fst A A).mapMatrix.prod (RingHom.snd A A).mapMatrix
  invFun M i j := (M.1 i j,M.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv M := by rfl
  map_mul' M N := map_mul ((RingHom.fst A A).mapMatrix.prod
    (RingHom.snd A A).mapMatrix) M N
  map_add' M N := map_add ((RingHom.fst A A).mapMatrix.prod
    (RingHom.snd A A).mapMatrix) M N

def split : GeneralLinearGroup I (A × A) ≃*
    (GeneralLinearGroup I A × GeneralLinearGroup I A) :=
  (Units.mapEquiv (matrixEquiv I A).toMulEquiv).trans MulEquiv.prodUnits

theorem split_fst (g : GeneralLinearGroup I (A × A)) :
    (split I A g).1=GeneralLinearGroup.map (RingHom.fst A A) g := rfl

theorem split_snd (g : GeneralLinearGroup I (A × A)) :
    (split I A g).2=GeneralLinearGroup.map (RingHom.snd A A) g := rfl

theorem split_symm_entry (g h : GeneralLinearGroup I A) (i j : I) :
    ((split I A).symm (g,h)).val i j=(g.val i j,h.val i j) := rfl

def swapF : MulAut (GeneralLinearGroup I (A × A)) :=
  (Units.mapEquiv (RingEquiv.prodComm : A × A ≃+* A × A).mapMatrix.toMulEquiv).trans
    (inverseTranspose I (A × A))

def dagger (M : Matrix I I (A × A)) : Matrix I I (A × A) :=
  (M.map (RingEquiv.prodComm : A × A ≃+* A × A)).transpose

theorem dagger_entry (M : Matrix I I (A × A)) (i j : I) :
    dagger I A M i j=((M j i).2,(M j i).1) := rfl

def unitary : Subgroup (GeneralLinearGroup I (A × A)) :=
  LangFixedTransporterR3.fixedSubgroup (swapF I A)

theorem mem_unitary_iff_gram (g : GeneralLinearGroup I (A × A)) :
    g ∈ unitary I A ↔ dagger I A g.val*g.val=1 := by
  change swapF I A g=g ↔ _
  have hv : ((swapF I A g)⁻¹*g).val=dagger I A g.val*g.val := rfl
  constructor
  · intro h
    rw [← hv,h,inv_mul_cancel]
    rfl
  · intro h
    have hh : (swapF I A g)⁻¹*g=1 := Units.ext (hv.trans h)
    exact inv_mul_eq_one.mp hh

theorem split_swapF (g : GeneralLinearGroup I (A × A)) :
    split I A (swapF I A g)=
      (inverseTranspose I A (split I A g).2,inverseTranspose I A (split I A g).1) := by
  apply Prod.ext <;> apply Units.ext <;> rfl

theorem inverseTranspose_twice (g : GeneralLinearGroup I A) :
    inverseTranspose I A (inverseTranspose I A g)=g :=
  (inverseTranspose I A).left_inv g

theorem mem_unitary_iff_snd (g : GeneralLinearGroup I (A × A)) :
    g ∈ unitary I A ↔ (split I A g).2=inverseTranspose I A (split I A g).1 := by
  change swapF I A g=g ↔ _
  constructor
  · intro h
    exact (congrArg Prod.snd ((split_swapF I A g).symm.trans
      (congrArg (split I A) h))).symm
  · intro h
    apply (split I A).injective
    rw [split_swapF]
    apply Prod.ext
    · exact (congrArg (inverseTranspose I A) h).trans (inverseTranspose_twice I A _)
    · exact h.symm

def embedding : GeneralLinearGroup I A →* GeneralLinearGroup I (A × A) :=
  (split I A).symm.toMonoidHom.comp
    ((MonoidHom.id _).prod (inverseTranspose I A).toMonoidHom)

theorem split_embedding (g : GeneralLinearGroup I A) :
    split I A (embedding I A g)=(g,inverseTranspose I A g) :=
  (split I A).apply_symm_apply _

theorem embedding_entry (g : GeneralLinearGroup I A) (i j : I) :
    (embedding I A g).val i j=(g.val i j,g.inv j i) := rfl

theorem embedding_mem (g : GeneralLinearGroup I A) :
    embedding I A g ∈ unitary I A := by
  rw [mem_unitary_iff_snd,split_embedding]

def equiv : unitary I A ≃* GeneralLinearGroup I A where
  toFun g := (split I A g.val).1
  invFun g := ⟨embedding I A g,embedding_mem I A g⟩
  left_inv g := by
    apply Subtype.ext
    apply (split I A).injective
    rw [split_embedding]
    exact Prod.ext rfl ((mem_unitary_iff_snd I A g.val).mp g.property).symm
  right_inv g := congrArg Prod.fst (split_embedding I A g)
  map_mul' g h := congrArg Prod.fst ((split I A).map_mul g.val h.val)

theorem equiv_apply (g : unitary I A) :
    equiv I A g=GeneralLinearGroup.map (RingHom.fst A A) g.val := rfl

theorem equiv_symm_val (g : GeneralLinearGroup I A) :
    ((equiv I A).symm g).val=embedding I A g := rfl

theorem equiv_inclusion_entry (g : unitary I A) (i j : I) :
    g.val.val i j=((equiv I A g).val i j,(equiv I A g).inv j i) := by
  have h := congrArg (fun x : unitary I A => x.val.val i j)
    ((equiv I A).symm_apply_apply g)
  exact h.symm

end Feit.SplitUnitaryProductRingR7
