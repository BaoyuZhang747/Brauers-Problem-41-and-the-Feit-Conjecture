import Feit.RingInvolutionUnitaryTransportR7
import Feit.QuadraticFiniteFieldTensorBaseChangeR7

/-! The actual quadratic unitary and special-unitary Gram groups become
GL and SL over every commutative L-algebra, through the SAME specified
quadratic embedding. The tensor splitting and involution comparison are
constructed theorems, not hypotheses. Original matrix/determinant squares
and naturality under every L-algebra map are retained. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticSplitUnitaryCoordinatesR7
open Matrix

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)
variable (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)
variable (A : Type*) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

abbrev unitary := RingInvolutionUnitaryTransportR7.unitary I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv

abbrev special := RingInvolutionUnitaryTransportR7.special I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv

def equiv : unitary I F K hquad A ≃* GeneralLinearGroup I A :=
  (RingInvolutionUnitaryTransportR7.equiv I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv (A × A)
    RingEquiv.prodComm (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv
      (QuadraticFiniteFieldTensorBaseChangeR7.equiv_involution F K hquad L e A)).trans
    (SplitUnitaryProductRingR7.equiv I A)

def specialEquiv : special I F K hquad A ≃* SpecialLinearGroup I A :=
  (RingInvolutionUnitaryTransportR7.specialEquiv I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv (A × A)
    RingEquiv.prodComm (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv
      (QuadraticFiniteFieldTensorBaseChangeR7.equiv_involution F K hquad L e A)).trans
    (SplitSpecialUnitaryProductRingR7.specialEquiv I A)

theorem equiv_matrix (g : unitary I F K hquad A) :
    GeneralLinearGroup.map (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingHom g.val=
      SplitUnitaryProductRingR7.embedding I A (equiv I F K hquad L e A g) := by
  let u := RingInvolutionUnitaryTransportR7.equiv I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv (A × A)
    RingEquiv.prodComm (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingEquiv
      (QuadraticFiniteFieldTensorBaseChangeR7.equiv_involution F K hquad L e A) g
  exact (congrArg Subtype.val ((SplitUnitaryProductRingR7.equiv I A).symm_apply_apply u)).symm

theorem equiv_entry (g : unitary I F K hquad A) (i j : I) :
    QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (g.val.val i j)=
      ((equiv I F K hquad L e A g).val i j,(equiv I F K hquad L e A g).inv j i) :=
  congrArg (fun x : GeneralLinearGroup I (A × A) => x.val i j)
    (equiv_matrix I F K hquad L e A g)

theorem equiv_symm_entry (g : GeneralLinearGroup I A) (i j : I) :
    QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (((equiv I F K hquad L e A).symm g).val.val i j)=
      (g.val i j,g.inv j i) := by
  rw [equiv_entry,MulEquiv.apply_symm_apply]

theorem determinant_pair (g : unitary I F K hquad A) :
    MulEquiv.prodUnits (Units.map (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toMonoidHom
      (GeneralLinearGroup.det g.val))=
        (GeneralLinearGroup.det (equiv I F K hquad L e A g),
          (GeneralLinearGroup.det (equiv I F K hquad L e A g))⁻¹) := by
  have h := GeneralLinearGroup.map_det (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingHom g.val
  have hh := congrArg MulEquiv.prodUnits h.symm
  exact hh.trans (by
    rw [equiv_matrix]
    exact SplitSpecialUnitaryProductRingR7.embedding_det I A _)

theorem specialEquiv_toGL (g : special I F K hquad A) :
    SpecialLinearGroup.toGL (specialEquiv I F K hquad L e A g)=
      equiv I F K hquad L e A g.val :=
  SplitSpecialUnitaryProductRingR7.specialEquiv_toGL I A _

theorem specialEquiv_entry (g : special I F K hquad A) (i j : I) :
    QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (g.val.val.val i j)=
      ((specialEquiv I F K hquad L e A g).val i j,
        ((specialEquiv I F K hquad L e A g)⁻¹).val j i) := by
  have h := equiv_entry I F K hquad L e A g.val i j
  rw [← specialEquiv_toGL I F K hquad L e A g] at h
  exact h

theorem specialEquiv_symm_entry (g : SpecialLinearGroup I A) (i j : I) :
    QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A (((specialEquiv I F K hquad L e A).symm g).val.val.val i j)=
      (g.val i j,(g⁻¹).val j i) := by
  rw [specialEquiv_entry,MulEquiv.apply_symm_apply]

variable (B : Type*) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem tensorMap_involution (x : K ⊗[F] A) :
    QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A x)=
      QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad B (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u a => rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy

def map : unitary I F K hquad A →* unitary I F K hquad B :=
  RingInvolutionUnitaryTransportR7.map I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv
    (K ⊗[F] B) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad B).toRingEquiv
    (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom (tensorMap_involution F K hquad L A B f)

def specialMap : special I F K hquad A →* special I F K hquad B :=
  RingInvolutionUnitaryTransportR7.specialMap I (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv
    (K ⊗[F] B) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad B).toRingEquiv
    (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom (tensorMap_involution F K hquad L A B f)

theorem map_toGL (g : unitary I F K hquad A) :
    (map I F K hquad L A B f g).val=
      GeneralLinearGroup.map (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom g.val := rfl

theorem specialMap_toGL (g : special I F K hquad A) :
    (specialMap I F K hquad L A B f g).val.val=
      GeneralLinearGroup.map (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom g.val.val := rfl

theorem equiv_natural (g : unitary I F K hquad A) :
    equiv I F K hquad L e B (map I F K hquad L A B f g)=
      GeneralLinearGroup.map f.toRingHom (equiv I F K hquad L e A g) := by
  apply Units.ext
  ext i j
  exact congrArg Prod.fst (QuadraticFiniteFieldTensorBaseChangeR7.equiv_natural F K hquad L e A B f (g.val.val i j))

theorem specialEquiv_natural (g : special I F K hquad A) :
    specialEquiv I F K hquad L e B (specialMap I F K hquad L A B f g)=
      SpecialLinearGroup.map f.toRingHom (specialEquiv I F K hquad L e A g) := by
  apply SpecialLinearGroup.toGL_injective
  calc
    SpecialLinearGroup.toGL (specialEquiv I F K hquad L e B
      (specialMap I F K hquad L A B f g))=
        equiv I F K hquad L e B (map I F K hquad L A B f g.val) :=
          specialEquiv_toGL I F K hquad L e B _
    _=GeneralLinearGroup.map f.toRingHom (equiv I F K hquad L e A g.val) :=
      equiv_natural I F K hquad L e A B f g.val
    _=GeneralLinearGroup.map f.toRingHom
      (SpecialLinearGroup.toGL (specialEquiv I F K hquad L e A g)) :=
        congrArg (GeneralLinearGroup.map f.toRingHom) (specialEquiv_toGL I F K hquad L e A g).symm
    _=SpecialLinearGroup.toGL
      (SpecialLinearGroup.map f.toRingHom (specialEquiv I F K hquad L e A g)) := Units.ext rfl

end Feit.QuadraticSplitUnitaryCoordinatesR7
