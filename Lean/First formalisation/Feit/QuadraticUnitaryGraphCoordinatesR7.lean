import Feit.RingInvolutionUnitaryGraphR7
import Feit.QuadraticUnitaryOriginalPointsR7
import Feit.SpecialLinearCorrectedGraphR6
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! The actual quadratic tensor involution becomes inverse transpose in the
SAME-e split GL/SL coordinates. Original standard GU/SU graph actions and
all base-algebra map squares commute with these exact constructions. -/

noncomputable section
open scoped TensorProduct
namespace Feit.QuadraticUnitaryGraphCoordinatesR7
open Matrix QuadraticSplitUnitaryCoordinatesR7
open GeneralLinearCorrectedGraphR6 (inverseTranspose)

variable (I : Type*) [Fintype I] [DecidableEq I]
  (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2)
  (A : Type*) [CommRing A] [Algebra F A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem specialGraph_toGL (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.inverseTranspose I A g)=
      inverseTranspose I A (SpecialLinearGroup.toGL g) :=
  SpecialLinearCorrectedGraphR6.inverseTransposeValue_toGL I A g

def action : MulAut (unitary I F K hquad A) :=
  RingInvolutionUnitaryGraphR7.coefficientAction I _
    (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv

def specialAction : MulAut (special I F K hquad A) :=
  RingInvolutionUnitaryGraphR7.specialAction I _
    (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingEquiv

theorem action_toGL (g : unitary I F K hquad A) :
    (action I F K hquad A g).val=GeneralLinearGroup.map
      (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingHom g.val := rfl

theorem action_toGraph (g : unitary I F K hquad A) :
    (action I F K hquad A g).val=inverseTranspose I _ g.val :=
  RingInvolutionUnitaryGraphR7.coefficient_toGraph I _ _ g

theorem specialAction_toGL (g : special I F K hquad A) :
    (specialAction I F K hquad A g).val.val=GeneralLinearGroup.map
      (QuadraticFiniteFieldTensorBaseChangeR7.involution F K hquad A).toRingHom g.val.val := rfl

theorem specialAction_toGraph (g : special I F K hquad A) :
    (specialAction I F K hquad A g).val.val=inverseTranspose I _ g.val.val :=
  RingInvolutionUnitaryGraphR7.special_toGraph I _ _ g

variable (L : Type*) [Field L] [Algebra F L] (e : K →ₐ[F] L)
  [Algebra L A] [IsScalarTower F L A]

def firstCoordinate : (K ⊗[F] A) →+* A :=
  (RingHom.fst A A).comp (QuadraticFiniteFieldTensorBaseChangeR7.equiv F K hquad L e A).toRingHom

theorem equiv_as_map (g : unitary I F K hquad A) :
    equiv I F K hquad L e A g=GeneralLinearGroup.map
      (firstCoordinate F K hquad A L e) g.val := by
  apply Units.ext
  ext i j
  exact (congrArg Prod.fst (equiv_entry I F K hquad L e A g i j)).symm

theorem equiv_action (g : unitary I F K hquad A) :
    equiv I F K hquad L e A (action I F K hquad A g)=
      inverseTranspose I A (equiv I F K hquad L e A g) := by
  calc
    _=GeneralLinearGroup.map (firstCoordinate F K hquad A L e)
        (action I F K hquad A g).val := equiv_as_map I F K hquad A L e _
    _=GeneralLinearGroup.map (firstCoordinate F K hquad A L e)
        (inverseTranspose I _ g.val) := congrArg _ (action_toGraph I F K hquad A g)
    _=inverseTranspose I A (GeneralLinearGroup.map (firstCoordinate F K hquad A L e) g.val) :=
      SplitUnitaryNaturalityR7.inverseTranspose_natural I _ A (firstCoordinate F K hquad A L e) g.val
    _=_ := congrArg (inverseTranspose I A) (equiv_as_map I F K hquad A L e g).symm

theorem specialEquiv_action (g : special I F K hquad A) :
    specialEquiv I F K hquad L e A (specialAction I F K hquad A g)=
      SpecialLinearCorrectedGraphR6.inverseTranspose I A (specialEquiv I F K hquad L e A g) := by
  apply SpecialLinearGroup.toGL_injective
  rw [specialGraph_toGL,
    specialEquiv_toGL,specialEquiv_toGL]
  exact equiv_action I F K hquad A L e g.val

variable (B : Type*) [CommRing B] [Algebra F B] [Algebra L B] [IsScalarTower F L B]
  (f : A →ₐ[L] B)

theorem action_natural (g : unitary I F K hquad A) :
    map I F K hquad L A B f (action I F K hquad A g)=
      action I F K hquad B (map I F K hquad L A B f g) :=
  RingInvolutionUnitaryGraphR7.coefficient_natural I _ _ _ _
    (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom
    (tensorMap_involution F K hquad L A B f) g

theorem specialAction_natural (g : special I F K hquad A) :
    specialMap I F K hquad L A B f (specialAction I F K hquad A g)=
      specialAction I F K hquad B (specialMap I F K hquad L A B f g) :=
  RingInvolutionUnitaryGraphR7.special_natural I _ _ _ _
    (QuadraticFiniteFieldTensorBaseChangeR7.tensorMap F K L A B f).toRingHom
    (tensorMap_involution F K hquad L A B f) g

open QuadraticUnitaryOriginalPointsR7 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (n : ℕ)

theorem original_graph_square (g : standardGU F K hquad n) :
    action (Fin n) F K hquad A (baseChangeGU F K hquad n A g)=
      baseChangeGU F K hquad n A (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n g) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

theorem original_special_graph_square (g : standardSU F K hquad n) :
    specialAction (Fin n) F K hquad A (baseChangeSU F K hquad n A g)=
      baseChangeSU F K hquad n A (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n g) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

theorem original_coordinate_graph (g : standardGU F K hquad n) :
    equiv (Fin n) F K hquad L e A
      (baseChangeGU F K hquad n A (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n g))=
        inverseTranspose (Fin n) A (GeneralLinearGroup.map ((algebraMap L A).comp e.toRingHom) g.val) := by
  rw [← original_graph_square,equiv_action,original_coordinate]

theorem original_special_coordinate_graph (g : standardSU F K hquad n) :
    SpecialLinearGroup.toGL (specialEquiv (Fin n) F K hquad L e A
      (baseChangeSU F K hquad n A (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n g)))=
        inverseTranspose (Fin n) A (GeneralLinearGroup.map ((algebraMap L A).comp e.toRingHom) g.val) := by
  rw [← original_special_graph_square,specialEquiv_action,
    specialGraph_toGL,original_special_coordinate]

end Feit.QuadraticUnitaryGraphCoordinatesR7
