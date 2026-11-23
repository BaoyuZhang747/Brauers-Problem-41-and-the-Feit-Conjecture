import Feit.SpecialLinearInnerGraphSchemeR8
import Feit.SpecialLinearFrobeniusConjugacySchemeR8

/-! Literal scheme commutation of inner/graph actions with the original
polynomial Frobenius. The inner matrix is genuinely Frobenius fixed, and
the all-algebra square is inherited from the checked base-change proof. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearInnerGraphFrobeniusR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPolynomialSchemeR8
open SpecialLinearAmbientSchemeR6 SpecialLinearNaturalSchemeMapR8
open FiniteFieldFixedMatricesR3 StandardUnitaryMatrixActionsR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (I : Type) [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (r : ℕ)
  (hq : Nat.card F=p^r)

theorem graph_commutes_word (b : Bool) (e : Equiv.Perm I) :
    (graphAut L I).hom ≫ word L I p r b e=
      word L I p r b e ≫ (graphAut L I).hom := by
  apply scheme_hom_ext L I
  intro A x
  simp only [Grp.comp_hom_hom,←Category.assoc]
  change ambientPointEquiv L I A
    ((x ≫ (graph L I).hom.hom) ≫ (word L I p r b e).hom.hom)=
      ambientPointEquiv L I A
        ((x ≫ (word L I p r b e).hom.hom) ≫ (graph L I).hom.hom)
  rw [word_point,graph_point,graph_point,word_point]
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [SpecialLinearPolynomialActionsR8.graph_reindex,
      SpecialLinearPolynomialActionsR8.graph_power]
  · simp only [↓reduceIte]
    rw [SpecialLinearPolynomialActionsR8.graph_power,
      SpecialLinearPolynomialActionsR8.graph_square,
      SpecialLinearPolynomialActionsR8.graph_reindex,
      SpecialLinearPolynomialActionsR8.graph_square]

theorem graphHom_commutes_word (a : Multiplicative (ZMod 2))
    (b : Bool) (e : Equiv.Perm I) :
    (graphHom L I a).hom ≫ word L I p r b e=
      word L I p r b e ≫ (graphHom L I a).hom := by
  by_cases ha:a=1
  · subst a
    rw [map_one]
    change (𝟙 _) ≫ word L I p r b e=word L I p r b e ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  · change (if a=1 then (1 : CategoryTheory.Aut _) else graphAut L I).hom ≫ _=
      _ ≫ (if a=1 then (1 : CategoryTheory.Aut _) else graphAut L I).hom
    rw [if_neg ha]
    exact graph_commutes_word L I p r b e

include hq in
theorem inner_commutes_word (b : Bool) (C : GeneralLinearGroup I L)
    (hC : matrixAction L (qFrobeniusEquiv F L) b C=C) :
    (innerHom L I C).hom ≫ word L I p r b 1=
      word L I p r b 1 ≫ (innerHom L I C).hom := by
  apply SpecialLinearFrobeniusConjugacySchemeR8.scheme_square F L I p r hq 1 1 b C
  have hp : MatrixPermutationConjugationR3.permutationUnit L (1:Equiv.Perm I)=
      (1:GeneralLinearGroup I L) := map_one _
  simpa only [hp,one_mul,mul_one] using hC

include hq in
theorem action_commutes_word (b : Bool) (C : GeneralLinearGroup I L)
    (hC : matrixAction L (qFrobeniusEquiv F L) b C=C)
    (a : Multiplicative (ZMod 2)) :
    (action L I (⟨C,a⟩ : SemidirectProduct _ _ (matrixGraphHom L I))).hom ≫
      word L I p r b 1=
    word L I p r b 1 ≫
      (action L I (⟨C,a⟩ : SemidirectProduct _ _ (matrixGraphHom L I))).hom := by
  rw [action_element]
  change ((graphHom L I a).hom ≫ (innerHom L I C).hom) ≫ _=
    _ ≫ ((graphHom L I a).hom ≫ (innerHom L I C).hom)
  rw [Category.assoc,inner_commutes_word F L I p r hq b C hC,
    ←Category.assoc,graphHom_commutes_word,Category.assoc]

end Feit.SpecialLinearInnerGraphFrobeniusR8
