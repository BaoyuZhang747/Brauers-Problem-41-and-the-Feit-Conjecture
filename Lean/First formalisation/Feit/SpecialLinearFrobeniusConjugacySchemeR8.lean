import Feit.MatrixSemilinearBaseChangeR8
import Feit.SpecialLinearInnerSchemeR8
import Feit.ClassicalBlockPolynomialFrobeniusR8

/-! The same actual base matrix conjugates the two genuine polynomial
Frobenius morphisms on SL. Equality is proved on every commutative test
algebra and then on represented scheme maps, not inferred from L-points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearFrobeniusConjugacySchemeR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 SpecialLinearAmbientSchemeR6
open MatrixSemilinearBaseChangeR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type) [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (r : ℕ)
  (hq : Nat.card F=ell^r)
  (e p : Equiv.Perm I) (b : Bool) (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e*matrixAction L (qFrobeniusEquiv F L) b C=
    C*permutationUnit L p)

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

def operation (A : Type) [CommRing A] [Algebra L A] (e : Equiv.Perm I) :
    SpecialLinearGroup I A → SpecialLinearGroup I A := fun g=>
  SpecialLinearCorrectedGraphR6.reindex I A e
    (if b then SpecialLinearCorrectedGraphR6.inverseTranspose I A
      (SpecialLinearPolynomialActionsR8.power L I ell r A g)
    else SpecialLinearPolynomialActionsR8.power L I ell r A g)

theorem operation_toGL (A : Type) [CommRing A] [Algebra L A]
    (e : Equiv.Perm I) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (operation L I ell r b A e g)=
      frobenius I A (SpecialLinearPolynomialActionsR8.scalarPower L ell r A) b e
        (SpecialLinearGroup.toGL g) := by
  have hpower : SpecialLinearGroup.toGL (SpecialLinearPolynomialActionsR8.power L I ell r A g)=
      GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L ell r A)
        (SpecialLinearGroup.toGL g) := Units.ext rfl
  have hreindex (s : SpecialLinearGroup I A) :
      SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex I A e s)=
        Units.mapEquiv (Matrix.reindexRingEquiv A e).toMulEquiv (SpecialLinearGroup.toGL s) :=
    Units.ext rfl
  cases b
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.reindex I A e
      (SpecialLinearPolynomialActionsR8.power L I ell r A g))=_
    rw [hreindex,hpower]
    exact reindex_units_eq_conjugation A e _
  · change SpecialLinearGroup.toGL (SpecialLinearCorrectedGraphR6.corrected I A e
      (SpecialLinearPolynomialActionsR8.power L I ell r A g))=_
    rw [SpecialLinearCorrectedGraphR6.corrected_toGL,
      GeneralLinearCorrectedGraphR6.corrected_conjugation,hpower]
    rfl

include hq in
theorem scalar_compatible (A : Type) [CommRing A] [Algebra L A] (x : L) :
    SpecialLinearPolynomialActionsR8.scalarPower L ell r A (algebraMap L A x)=
      algebraMap L A (qFrobeniusEquiv F L x) := by
  change (algebraMap L A x)^(ell^r)=_
  rw [qFrobeniusEquiv_apply,hq,map_pow]

include hq hC in
theorem all_algebra_square (A : Type) [CommRing A] [Algebra L A]
    (g : SpecialLinearGroup I A) :
    operation L I ell r b A e (SpecialLinearConjugateCoordinatesR7.conjugation I A
      (GeneralLinearInnerSchemeR7.baseMatrix L I C A) g)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix L I C A) (operation L I ell r b A p g) := by
  apply SpecialLinearGroup.toGL_injective
  rw [operation_toGL,SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,operation_toGL]
  exact conjugation_square I L (qFrobeniusEquiv F L) b e p C hC A
    (SpecialLinearPolynomialActionsR8.scalarPower L ell r A)
    (scalar_compatible F L ell r hq A) (SpecialLinearGroup.toGL g)

theorem inner_point (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv L I A (x ≫ (SpecialLinearInnerSchemeR8.schemeIso L I C).hom.hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix L I C A) (ambientPointEquiv L I A x) := by
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  exact SpecialLinearInnerSchemeR8.schemeIso_point_toGL L I C A x

include hq hC in
theorem scheme_square :
    (SpecialLinearInnerSchemeR8.schemeIso L I C).hom ≫
      SpecialLinearPolynomialSchemeR8.word L I ell r b e=
    SpecialLinearPolynomialSchemeR8.word L I ell r b p ≫
      (SpecialLinearInnerSchemeR8.schemeIso L I C).hom := by
  apply SpecialLinearNaturalSchemeMapR8.scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [SpecialLinearPolynomialSchemeR8.word_point,inner_point,inner_point,
    SpecialLinearPolynomialSchemeR8.word_point]
  exact all_algebra_square F L I ell r hq e p b C hC A _

end Feit.SpecialLinearFrobeniusConjugacySchemeR8
