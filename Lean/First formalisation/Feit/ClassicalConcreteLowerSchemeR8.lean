import Feit.ClassicalConcreteLowerImageR8
import Feit.SpecialLinearConjugateAmbientSchemeR8
import Feit.ClassicalBlockRationalSchemePointsR8

/-! The chosen Cp-image rational subgroup is exactly the rational ambient
points factoring through the SAME conjugated closed weight-centralizer
inclusion. No replacement target weight subgroup or point-density claim. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteLowerSchemeR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open SpecialLinearAmbientSchemeR6 ClassicalBlockRationalSchemePointsR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "A" => CommAlgCat.of L L

theorem rational_factors_iff (g : rationalGroup F L D false) :
    (∃ f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin D.n) w).X, f ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin D.n) w C).hom.hom=
        rationalPoint F L D false g) ↔
      g∈ClassicalConcreteLowerImageR8.image F L D p w hw C hC := by
  rw [SpecialLinearConjugateAmbientSchemeR8.factors_iff,
    ClassicalConcreteLowerImageR8.mem_image_iff]
  change SpecialLinearGroup.toGL
    ((SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) L
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin D.n) C L)).symm
        (ambientPointEquiv L (Fin D.n) A (rationalPoint F L D false g)))∈
      GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) w L ↔ _
  have hconj (s : SpecialLinearGroup (Fin D.n) L) :
      SpecialLinearGroup.toGL
        ((SpecialLinearConjugateCoordinatesR7.conjugation (Fin D.n) L
          (GeneralLinearInnerSchemeR7.baseMatrix L (Fin D.n) C L)).symm s)=
      (GeneralLinearInnerSchemeR7.baseMatrix L (Fin D.n) C L)⁻¹*
        SpecialLinearGroup.toGL s*GeneralLinearInnerSchemeR7.baseMatrix L (Fin D.n) C L :=
    Units.ext rfl
  have hbase : GeneralLinearInnerSchemeR7.baseMatrix L (Fin D.n) C L=C := Units.ext rfl
  rw [hconj,rationalPoint_matrix,hbase]

end Feit.ClassicalConcreteLowerSchemeR8
