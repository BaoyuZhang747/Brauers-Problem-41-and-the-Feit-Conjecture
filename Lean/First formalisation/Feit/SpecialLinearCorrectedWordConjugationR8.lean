import Feit.SpecialLinearCorrectedPrimeSchemeR8
import Feit.SpecialLinearInnerGraphSchemePointsR8

/-! The exact scalar-extended conjugator for a polynomial word with an
arbitrary permutation. The square is proved over all commutative algebras;
no inverse Frobenius on test algebras or point-density principle is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCorrectedWordConjugationR8
open MatrixSemilinearBaseChangeR8 SpecialLinearAmbientSchemeR6
open SpecialLinearInnerGraphSchemeR8 SpecialLinearNaturalSchemeMapR8
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b : Bool) (e : Equiv.Perm I)

def matrixWord : GeneralLinearGroup I L →* GeneralLinearGroup I L :=
  frobenius I L (SpecialLinearPolynomialActionsR8.scalarPower L p k L) b e

theorem base_word (C : GeneralLinearGroup I L) (A : CommAlgCat L) :
    frobenius I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b e
      (GeneralLinearInnerSchemeR7.baseMatrix L I C A)=
    GeneralLinearInnerSchemeR7.baseMatrix L I (matrixWord L I p k b e C) A := by
  change MatrixPermutationConjugationR3.permutationUnit A e *
      word I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b
        (GeneralLinearGroup.map (algebraMap L A) C) *
      (MatrixPermutationConjugationR3.permutationUnit A e)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A)
      (MatrixPermutationConjugationR3.permutationUnit L e *
        word I L (SpecialLinearPolynomialActionsR8.scalarPower L p k L) b C *
        (MatrixPermutationConjugationR3.permutationUnit L e)⁻¹)
  rw [map_mul,map_mul,map_inv,permutation_map]
  rw [word_natural I L A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k L)
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) (algebraMap L A)
    (by intro x; exact (map_pow (algebraMap L A) x (p^k)).symm) b C]

theorem inner_word (C : GeneralLinearGroup I L) :
    (innerHom L I C).hom ≫ SpecialLinearPolynomialSchemeR8.word L I p k b e =
      SpecialLinearPolynomialSchemeR8.word L I p k b e ≫
        (innerHom L I (matrixWord L I p k b e C)).hom := by
  apply scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearPolynomialSchemeR8.word_point,
    SpecialLinearInnerGraphSchemePointsR8.innerHom_point,
    SpecialLinearInnerGraphSchemePointsR8.innerHom_point,
    SpecialLinearPolynomialSchemeR8.word_point]
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p k b A e
    (SpecialLinearConjugateCoordinatesR7.conjugation I A _ (ambientPointEquiv L I A x))) =
      SpecialLinearGroup.toGL (SpecialLinearConjugateCoordinatesR7.conjugation I A _
        (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p k b A e
          (ambientPointEquiv L I A x)))
  rw [SpecialLinearFrobeniusConjugacySchemeR8.operation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearFrobeniusConjugacySchemeR8.operation_toGL,
    map_mul,map_mul,map_inv,base_word]

theorem corrected_inner (Y C : GeneralLinearGroup I L) :
    (innerHom L I C).hom ≫ SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b e Y =
      SpecialLinearPolynomialSchemeR8.word L I p k b e ≫
        (innerHom L I (Y * matrixWord L I p k b e C)).hom := by
  change (innerHom L I C).hom ≫
      (SpecialLinearPolynomialSchemeR8.word L I p k b e ≫ (innerHom L I Y).hom) = _
  rw [←Category.assoc,inner_word,Category.assoc,map_mul]
  rfl

end Feit.SpecialLinearCorrectedWordConjugationR8
