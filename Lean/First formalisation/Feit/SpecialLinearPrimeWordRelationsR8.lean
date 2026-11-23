import Feit.SpecialLinearCorrectedPrimeSchemeR8
import Feit.SpecialLinearInnerGraphSchemePointsR8
import Feit.SpecialLinearInnerGraphFrobeniusR8
import Feit.SpecialLinearPolynomialPeriodR8
import Feit.CorrectedAutomorphismNormR6

/-! Polynomial word commutation and the exact ordered matrix correction
in its scheme power. Every intertwining identity is proved on all test
algebras; no finite-point equality is promoted to a scheme identity. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearPrimeWordRelationsR8
open SpecialLinearPolynomialSchemeR8 SpecialLinearInnerGraphSchemeR8
open SpecialLinearAmbientSchemeR6 SpecialLinearNaturalSchemeMapR8
open SpecialLinearInnerGraphSchemePointsR8 MatrixSemilinearBaseChangeR8
open CorrectedAutomorphismNormR6
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

theorem word_product (k : ℕ) (b : Bool) :
    End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1)=
      (if b then End.of (graph L I) else 1)*End.of (power L I p k) := by
  rw [SpecialLinearPolynomialPeriodR8.word_as_product,reindex_identity]
  change (1 : End G)* (if b then End.of (graph L I) else 1) * End.of (power L I p k)=_
  rw [one_mul]

theorem word_commutes (k r : ℕ) (b c : Bool) :
    SpecialLinearPolynomialSchemeR8.word L I p k b 1 ≫
      SpecialLinearPolynomialSchemeR8.word L I p r c 1=
    SpecialLinearPolynomialSchemeR8.word L I p r c 1 ≫
      SpecialLinearPolynomialSchemeR8.word L I p k b 1 := by
  have hp : Commute (End.of (power L I p k)) (End.of (power L I p r)) := by
    change power L I p r ≫ power L I p k=power L I p k ≫ power L I p r
    rw [←power_add,←power_add,Nat.add_comm k r]
  have hgp (s : ℕ) : Commute (End.of (graph L I)) (End.of (power L I p s)) :=
    (graph_power L I p s).symm
  have hh : Commute (End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1))
      (End.of (SpecialLinearPolynomialSchemeR8.word L I p r c 1)) := by
    rw [word_product,word_product]
    cases b <;> cases c
    · simpa only [Bool.false_eq_true,↓reduceIte,one_mul] using hp
    · simpa only [Bool.false_eq_true,↓reduceIte,one_mul] using (hgp k).symm.mul_right hp
    · simpa only [Bool.false_eq_true,↓reduceIte,one_mul] using (hgp r).mul_left hp
    · exact ((Commute.refl (End.of (graph L I))).mul_right (hgp r)).mul_left
        ((hgp k).symm.mul_right hp)
  exact hh.symm

theorem word_power (k r : ℕ) (b : Bool) :
    (End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1))^r=
      (if b then End.of (graph L I) else (1 : End G))^r*
        End.of (power L I p (k*r)) := by
  have hc : Commute (if b then End.of (graph L I) else (1 : End G))
      (End.of (power L I p k)) := by
    cases b
    · exact Commute.one_left _
    · exact (graph_power L I p k).symm
  rw [word_product,hc.mul_pow,SpecialLinearPolynomialPeriodR8.power_iterate]

theorem base_word (k : ℕ) (b : Bool) (C : GeneralLinearGroup I L) (A : CommAlgCat L) :
    frobenius I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b 1
      (GeneralLinearInnerSchemeR7.baseMatrix L I C A)=
    GeneralLinearInnerSchemeR7.baseMatrix L I
      (StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L p k) b C) A := by
  have hp : MatrixPermutationConjugationR3.permutationUnit A (1:Equiv.Perm I)=
      (1:GeneralLinearGroup I A) := map_one _
  change MatrixPermutationConjugationR3.permutationUnit A 1*
    MatrixSemilinearBaseChangeR8.word I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b
      (GeneralLinearGroup.map (algebraMap L A) C)*
    (MatrixPermutationConjugationR3.permutationUnit A 1)⁻¹=_
  rw [hp,one_mul,inv_one,mul_one,
    word_natural I L A (iterateFrobeniusEquiv L p k).toRingHom
      (SpecialLinearPolynomialActionsR8.scalarPower L p k A) (algebraMap L A)
      (by intro x;exact (map_pow (algebraMap L A) x (p^k)).symm) b C,
    word_field]
  rfl

theorem inner_word (k : ℕ) (b : Bool) (C : GeneralLinearGroup I L) :
    (innerHom L I C).hom ≫ SpecialLinearPolynomialSchemeR8.word L I p k b 1=
      SpecialLinearPolynomialSchemeR8.word L I p k b 1 ≫
        (innerHom L I (StandardUnitaryMatrixActionsR7.matrixAction L
          (iterateFrobeniusEquiv L p k) b C)).hom := by
  apply scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  rw [word_point,innerHom_point,innerHom_point,word_point]
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p k b A 1
    (SpecialLinearConjugateCoordinatesR7.conjugation I A _ (ambientPointEquiv L I A x)))=
      SpecialLinearGroup.toGL (SpecialLinearConjugateCoordinatesR7.conjugation I A _
        (SpecialLinearFrobeniusConjugacySchemeR8.operation L I p k b A 1 (ambientPointEquiv L I A x)))
  rw [SpecialLinearFrobeniusConjugacySchemeR8.operation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearFrobeniusConjugacySchemeR8.operation_toGL,map_mul,map_mul,map_inv,base_word]

theorem corrected_power (k r : ℕ) (b : Bool) (Y : GeneralLinearGroup I L) :
    (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y))^r=
      ((End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1))^r) ≫
        (innerHom L I (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
          (iterateFrobeniusEquiv L p k) b) Y r)).hom := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,orderedNorm_zero,map_one]
    change (𝟙 G)=(𝟙 G) ≫ (𝟙 G)
    exact (Category.id_comp _).symm
  | succ r ih =>
    rw [pow_succ',End.mul_def,ih]
    change (_ ≫ (innerHom L I _).hom) ≫
      (SpecialLinearPolynomialSchemeR8.word L I p k b 1 ≫ (innerHom L I Y).hom)=_
    rw [Category.assoc,←Category.assoc (innerHom L I _).hom,inner_word,
      Category.assoc]
    rw [orderedNorm_succ,map_mul]
    simp only [Aut.Aut_mul_def,Iso.trans_hom,pow_succ',End.mul_def,Category.assoc]

section Finite
variable (F : Type) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (f : ℕ) (hq : Nat.card F=p^f)
include hq in
theorem corrected_commutes_F (k : ℕ) (b c : Bool) (Y : GeneralLinearGroup I L)
    (hY : StandardUnitaryMatrixActionsR7.matrixAction L
      (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) c Y=Y) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y ≫
      SpecialLinearPolynomialSchemeR8.word L I p f c 1=
    SpecialLinearPolynomialSchemeR8.word L I p f c 1 ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y := by
  change (SpecialLinearPolynomialSchemeR8.word L I p k b 1 ≫ (innerHom L I Y).hom) ≫ _=
    _ ≫ (SpecialLinearPolynomialSchemeR8.word L I p k b 1 ≫ (innerHom L I Y).hom)
  rw [Category.assoc,SpecialLinearInnerGraphFrobeniusR8.inner_commutes_word F L I p f hq c Y hY,
    ←Category.assoc,word_commutes,Category.assoc]
end Finite
end Feit.SpecialLinearPrimeWordRelationsR8
