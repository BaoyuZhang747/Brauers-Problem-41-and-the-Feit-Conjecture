import Feit.SpecialLinearLeviRestrictionR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8

/-! Actual polynomial Frobenius/optional-graph/permutation words restrict to
the SAME conjugated source equality-weight Levi. All-algebra preservation
is derived from the literal matrix conjugacy and weight-fiber permutation.
No inverse Frobenius or independent preservation hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLeviPolynomialR8
open SpecialLinearWeightBlocksR6 SpecialLinearCorrectedGraphR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearFrobeniusConjugacySchemeR8 SpecialLinearLeviRestrictionR8

section Ring
variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem inverseTranspose_mem (g : SpecialLinearGroup I A)
    (hg : g ∈ specialCentralizer I w A) :
    inverseTranspose I A g ∈ specialCentralizer I w A := by
  apply (mem_specialCentralizer I w A _).mpr
  intro i j hij
  change (g⁻¹).val j i=0
  exact (mem_specialCentralizer I w A (g⁻¹)).mp
    ((specialCentralizer I w A).inv_mem hg) j i (Ne.symm hij)

theorem reindex_mem (e : Equiv.Perm I)
    (he : ∀ i j,w (e i)=w (e j) ↔ w i=w j)
    (g : SpecialLinearGroup I A) (hg : g ∈ specialCentralizer I w A) :
    reindex I A e g ∈ specialCentralizer I w A := by
  apply (mem_specialCentralizer I w A _).mpr
  intro i j hij
  change g.val (e.symm i) (e.symm j)=0
  apply (mem_specialCentralizer I w A g).mp hg
  intro h
  apply hij
  simpa only [Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).mpr h
end Ring

section Polynomial
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (r : ℕ) (b : Bool)
  (w : I → ℤ) (p : Equiv.Perm I)
  (hp : ∀ i j,w (p i)=w (p j) ↔ w i=w j)

theorem power_mem (A : Type) [CommRing A] [Algebra L A]
    (g : SpecialLinearGroup I A) (hg : g ∈ specialCentralizer I w A) :
    SpecialLinearPolynomialActionsR8.power L I ell r A g ∈ specialCentralizer I w A :=
  (specialMap I w (SpecialLinearPolynomialActionsR8.scalarPower L ell r A) ⟨g,hg⟩).property

include hp in
theorem operation_mem (A : Type) [CommRing A] [Algebra L A]
    (g : SpecialLinearGroup I A) (hg : g ∈ specialCentralizer I w A) :
    operation L I ell r b A p g ∈ specialCentralizer I w A := by
  have hpower := power_mem L I ell r w A g hg
  cases b
  · exact reindex_mem I w A p hp _ hpower
  · exact reindex_mem I w A p hp _ (inverseTranspose_mem I w A _ hpower)
end Polynomial

section Conjugated
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type) [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (r : ℕ)
  (hq : Nat.card F=ell^r) (e p : Equiv.Perm I) (b : Bool)
  (C : GeneralLinearGroup I L)
  (hC : MatrixPermutationConjugationR3.permutationUnit L e *
    StandardUnitaryMatrixActionsR7.matrixAction L (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) b C =
      C * MatrixPermutationConjugationR3.permutationUnit L p)
  (w : I → ℤ) (hp : ∀ i j,w (p i)=w (p j) ↔ w i=w j)

include hq hC hp in
theorem preserves_word :
    Preserves L I w C (SpecialLinearPolynomialSchemeR8.word L I ell r b e) := by
  intro A f
  rw [←Category.assoc,SpecialLinearPolynomialSchemeR8.word_point]
  change (SpecialLinearConjugateCoordinatesR7.conjugation I A
    (GeneralLinearInnerSchemeR7.baseMatrix L I C A)).symm
      (operation L I ell r b A e (ambientPointEquiv L I A
        (f ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C).hom.hom))) ∈ _
  rw [SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    all_algebra_square F L I ell r hq e p b C hC A,MulEquiv.symm_apply_apply]
  exact operation_mem L I ell r b w p hp A _ (pointEquiv L I w A f).property

def lowerWord : End (specialGroup L I w) :=
  restrict L I w C (SpecialLinearPolynomialSchemeR8.word L I ell r b e)
    (preserves_word F L I ell r hq e p b C hC w hp)

theorem lowerWord_square :
    lowerWord F L I ell r hq e p b C hC w hp ≫
      SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C =
    SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C ≫
      SpecialLinearPolynomialSchemeR8.word L I ell r b e :=
  restrict_square L I w C _ (preserves_word F L I ell r hq e p b C hC w hp)

theorem lowerWord_point (A : CommAlgCat L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L I w).X) :
    (pointEquiv L I w A (f ≫ (lowerWord F L I ell r hq e p b C hC w hp).hom.hom)).val =
      operation L I ell r b A p (pointEquiv L I w A f).val := by
  apply (SpecialLinearConjugateCoordinatesR7.conjugation I A
    (GeneralLinearInnerSchemeR7.baseMatrix L I C A)).injective
  have hs := restrict_point_square L I w C _
    (preserves_word F L I ell r hq e p b C hC w hp) A f
  have h := congrArg (ambientPointEquiv L I A) hs
  rw [SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    SpecialLinearPolynomialSchemeR8.word_point] at h
  change SpecialLinearConjugateCoordinatesR7.conjugation I A
    (GeneralLinearInnerSchemeR7.baseMatrix L I C A)
      (pointEquiv L I w A (f ≫ (lowerWord F L I ell r hq e p b C hC w hp).hom.hom)).val =
        operation L I ell r b A e (ambientPointEquiv L I A
          (f ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C).hom.hom)) at h
  rw [SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    all_algebra_square F L I ell r hq e p b C hC A] at h
  exact h
end Conjugated
end Feit.SpecialLinearLeviPolynomialR8
