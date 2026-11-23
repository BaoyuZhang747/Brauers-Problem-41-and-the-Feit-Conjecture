import Feit.QuadraticSplitUnitaryCoordinatesR7
import Feit.CenteredStandardSpecialUnitaryR3

/-! The original identity-Gram finite GU and SU map into their actual tensor
Gram groups by k ↦ k tensor 1. Under the constructed SAME-e split coordinates
this is exactly the original coefficient embedding, with no new isometry or
group-identification premise. The squares are natural in every base algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticUnitaryOriginalPointsR7
open Matrix CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)
variable (A : Type*) [CommRing A] [Algebra F A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

def constantMap : K →+* K ⊗[F] A := Algebra.TensorProduct.includeLeftRingHom

theorem constantMap_apply (k : K) : constantMap F K A k=k ⊗ₜ[F] (1:A) := rfl

theorem constantMap_involution (k : K) :
    constantMap F K A (sigma F K hquad k)=
      QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A (constantMap F K A k) := rfl

def standardEquiv : standardGU F K hquad n ≃*
    RingInvolutionUnitaryTransportR7.unitary (Fin n) K (sigma F K hquad).toRingEquiv :=
  MulEquiv.subgroupCongr (by
    ext g
    rw [mem_standardGU,RingInvolutionUnitaryTransportR7.mem_unitary_iff_gram]
    rfl)

def baseChangeGU : standardGU F K hquad n →*
    QuadraticSplitUnitaryCoordinatesR7.unitary (Fin n) F K hquad A :=
  (RingInvolutionUnitaryTransportR7.map (Fin n) K (sigma F K hquad).toRingEquiv
    (K ⊗[F] A) (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv
    (constantMap F K A) (constantMap_involution F K hquad A)).comp
    (standardEquiv F K hquad n).toMonoidHom

theorem baseChangeGU_toGL (g : standardGU F K hquad n) :
    (baseChangeGU F K hquad n A g).val=GeneralLinearGroup.map (constantMap F K A) g.val := rfl

theorem baseChangeGU_entry (g : standardGU F K hquad n) (i j : Fin n) :
    (baseChangeGU F K hquad n A g).val.val i j=g.val.val i j ⊗ₜ[F] (1:A) := rfl

def baseChangeSU : standardSU F K hquad n →*
    QuadraticSplitUnitaryCoordinatesR7.special (Fin n) F K hquad A where
  toFun g := ⟨baseChangeGU F K hquad n A (toGU F K hquad n g),by
    change GeneralLinearGroup.det (GeneralLinearGroup.map (constantMap F K A) g.val)=1
    have hd : GeneralLinearGroup.det g.val=1 :=
      Units.ext ((mem_standardSU F K hquad n g.val).mp g.property).2
    rw [GeneralLinearGroup.map_det,hd,map_one]⟩
  map_one' := Subtype.ext (map_one ((baseChangeGU F K hquad n A).comp (toGU F K hquad n)))
  map_mul' g h := Subtype.ext (map_mul ((baseChangeGU F K hquad n A).comp
    (toGU F K hquad n)) g h)

theorem baseChangeSU_toGL (g : standardSU F K hquad n) :
    (baseChangeSU F K hquad n A g).val.val=GeneralLinearGroup.map (constantMap F K A) g.val := rfl

variable (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)
  [Algebra L A] [IsScalarTower F L A]

theorem original_coordinate (g : standardGU F K hquad n) :
    QuadraticSplitUnitaryCoordinatesR7.equiv (Fin n) F K hquad L e A
      (baseChangeGU F K hquad n A g)=
        GeneralLinearGroup.map ((algebraMap L A).comp e.toRingHom) g.val := by
  apply Units.ext
  ext i j
  have hc := congrArg Prod.fst (QuadraticSplitUnitaryCoordinatesR7.equiv_entry
    (Fin n) F K hquad L e A (baseChangeGU F K hquad n A g) i j)
  have ht := congrArg Prod.fst
    (QuadraticFiniteFieldTensorBaseChangeR7.equiv_tmul F K hquad L e A (g.val.val i j) 1)
  apply hc.symm.trans
  rw [baseChangeGU_entry]
  change (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A
    (g.val.val i j ⊗ₜ[F] (1:A))).1=(algebraMap L A) (e (g.val.val i j))
  simpa only [mul_one] using ht

theorem original_special_coordinate (g : standardSU F K hquad n) :
    SpecialLinearGroup.toGL (QuadraticSplitUnitaryCoordinatesR7.specialEquiv
      (Fin n) F K hquad L e A (baseChangeSU F K hquad n A g))=
        GeneralLinearGroup.map ((algebraMap L A).comp e.toRingHom) g.val := by
  rw [QuadraticSplitUnitaryCoordinatesR7.specialEquiv_toGL]
  exact original_coordinate F K hquad n A L e (toGU F K hquad n g)

variable (B : Type*) [CommRing B] [Algebra L B] [Algebra F B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem baseChangeGU_natural (g : standardGU F K hquad n) :
    QuadraticSplitUnitaryCoordinatesR7.map (Fin n) F K hquad L A B f
      (baseChangeGU F K hquad n A g)=baseChangeGU F K hquad n B g := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  change QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f
    (g.val.val i j ⊗ₜ[F] (1:A))=g.val.val i j ⊗ₜ[F] (1:B)
  rw [QuadraticFiniteFieldTensorBaseChangeR7.tensorMap_tmul,map_one]

theorem baseChangeSU_natural (g : standardSU F K hquad n) :
    QuadraticSplitUnitaryCoordinatesR7.specialMap (Fin n) F K hquad L A B f
      (baseChangeSU F K hquad n A g)=baseChangeSU F K hquad n B g := by
  apply Subtype.ext
  exact baseChangeGU_natural F K hquad n A L B f (toGU F K hquad n g)

end Feit.QuadraticUnitaryOriginalPointsR7
