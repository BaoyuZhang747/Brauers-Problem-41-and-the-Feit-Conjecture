import Feit.SpecialLinearFrobeniusConjugacySchemeR8
import Feit.SourceOptionalWordMatrixR8
import Feit.MatrixPrimeFrobeniusR6

/-! The literal corrected prime-power word on the actual SL group scheme.
Its scalar operation is polynomial over every commutative test algebra.
Only at the base algebraically closed field is it compared with the
corresponding matrix automorphism; no inverse Frobenius scheme is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCorrectedPrimeSchemeR8
open SpecialLinearAmbientSchemeR6 SpecialLinearFrobeniusConjugacySchemeR8
open MatrixSemilinearBaseChangeR8 MatrixPermutationConjugationR3
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b : Bool)
  (e : Equiv.Perm I) (Y : GeneralLinearGroup I L)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

def morphism : G ⟶ G :=
  SpecialLinearPolynomialSchemeR8.word L I p k b e ≫
    (SpecialLinearInnerSchemeR8.schemeIso L I Y).hom

theorem point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv L I A (x ≫ (morphism L I p k b e Y).hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix L I Y A)
        (operation L I p k b A e (ambientPointEquiv L I A x)) := by
  simp only [morphism,Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearFrobeniusConjugacySchemeR8.inner_point,
    SpecialLinearPolynomialSchemeR8.word_point]
  rfl

theorem point_toGL (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv L I A
      (x ≫ (morphism L I p k b e Y).hom.hom))=
      GeneralLinearInnerSchemeR7.baseMatrix L I Y A*
        frobenius I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e
          (SpecialLinearGroup.toGL (ambientPointEquiv L I A x))*
        (GeneralLinearInnerSchemeR7.baseMatrix L I Y A)⁻¹ := by
  rw [point,SpecialLinearConjugateCoordinatesR7.conjugation_toGL,operation_toGL]

theorem baseMatrix_self :
    GeneralLinearInnerSchemeR7.baseMatrix L I Y (CommAlgCat.of L L)=Y := by
  apply Units.ext
  ext i j
  rfl

section Closed

theorem scalarPower_self :
    SpecialLinearPolynomialActionsR8.scalarPower L p k (CommAlgCat.of L L)=
      (iterateFrobeniusEquiv L p k).toRingHom := by
  ext x
  rfl

def matrixAction : MulAut (GeneralLinearGroup I L) :=
  MulAut.conj Y*WeightCentralizerFrobeniusPowerR6.ambient I L e b (iterateFrobeniusEquiv L p k)

theorem base_point
    (x : (algSpec (CommRingCat.of L)).obj (op (CommAlgCat.of L L)) ⟶ (G).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L)
      (x ≫ (morphism L I p k b e Y).hom.hom))=
      matrixAction L I p k b e Y
        (SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L) x)) := by
  rw [point_toGL,baseMatrix_self,scalarPower_self]
  change Y*(permutationUnit L e*word I L (iterateFrobeniusEquiv L p k).toRingHom b
      (SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L) x))*
        (permutationUnit L e)⁻¹)*Y⁻¹=
    Y*WeightCentralizerFrobeniusPowerR6.ambient I L e b (iterateFrobeniusEquiv L p k)
      (SpecialLinearGroup.toGL (ambientPointEquiv L I (CommAlgCat.of L L) x))*Y⁻¹
  rw [word_field,SourceOptionalWordMatrixR8.ambient_eq]
end Closed
end Feit.SpecialLinearCorrectedPrimeSchemeR8
