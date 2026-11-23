import Feit.FiniteSymmetricNewtonEvaluationR6
import Feit.MultialphabetSchurBasisR6
import Feit.FiniteSchurOmegaAdamsR6
import Feit.PartitionShapeLabelsR3

/-! The actual finite Schur expansion can be evaluated at arbitrary rational
power families, one family for each alphabet. The linear map is constructed
from the genuine Schur basis. Its value on a literal product is proved by
finite product/sum distributivity and the local symmetric algebra maps.
Thus the resulting Newton expansion is an equality of actual polynomials,
not a supplied coefficient comparison or characteristic-map input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetNewtonEvaluationR6
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open FiniteSchurTransposeR6 MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricProductR3 MultialphabetSchurBasisR6
open MvPolynomial

variable {A O : Type*} [CommRing A] [Algebra ℚ A]
  [Fintype O] [DecidableEq O]

def localEvaluate (n d : ℕ) (P : ℕ → A) : space ℚ n d →ₗ[ℚ] A where
  toFun p := FiniteSymmetricNewtonEvaluationR6.evaluate n P ⟨p.val,p.property.2⟩
  map_add' p q := by
    change FiniteSymmetricNewtonEvaluationR6.evaluate n P
      ((⟨p.val,p.property.2⟩ : symmetricSubalgebra (Fin n) ℚ) + ⟨q.val,q.property.2⟩) =
        FiniteSymmetricNewtonEvaluationR6.evaluate n P ⟨p.val,p.property.2⟩ +
          FiniteSymmetricNewtonEvaluationR6.evaluate n P ⟨q.val,q.property.2⟩
    exact map_add _ _ _
  map_smul' c p := by
    change FiniteSymmetricNewtonEvaluationR6.evaluate n P
      (c • (⟨p.val,p.property.2⟩ : symmetricSubalgebra (Fin n) ℚ)) =
        c • FiniteSymmetricNewtonEvaluationR6.evaluate n P ⟨p.val,p.property.2⟩
    exact map_smul _ c _

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (w : O → ℕ) (n N : ℕ) (hw : ∀o,0<w o) (P : O → ℕ → A)

def evaluate : MultialphabetSymmetricCoordinatesR3.space ℚ w n N →ₗ[ℚ] A :=
  (basis h hb ht ℚ w n N hw).constr ℚ
    (fun i => ∏o,localEvaluate n (i.1.val o).val (P o)
      (schurVector ℚ n _ (i.2 o)))

theorem evaluate_basis (i : Index w n N) :
    evaluate h hb ht w n N hw P (basis h hb ht ℚ w n N hw i) =
      ∏o,localEvaluate n (i.1.val o).val (P o) (schurVector ℚ n _ (i.2 o)) :=
  (basis h hb ht ℚ w n N hw).constr_basis ℚ _ i

theorem evaluate_expansion (p : MultialphabetSymmetricCoordinatesR3.space ℚ w n N) :
    evaluate h hb ht w n N hw P p =
      ∑i : Index w n N, (basis h hb ht ℚ w n N hw).repr p i •
        ∏o,localEvaluate n (i.1.val o).val (P o) (schurVector ℚ n _ (i.2 o)) :=
  (basis h hb ht ℚ w n N hw).constr_apply_fintype ℚ _ p

theorem evaluate_product (k : Patterns w N)
    (p : ∀o,space ℚ n (k.val o).val) :
    evaluate h hb ht w n N hw P (vector ℚ w n N k p) =
      ∏o,localEvaluate n (k.val o).val (P o) (p o) := by
  rw [evaluate_expansion,Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp_rw [basis_repr_product]
    calc
      (∑i : ∀o,Shapes n (k.val o).val,
        (∏o,(schurBasis h hb ht ℚ n _).repr (p o) (i o)) •
          ∏o,localEvaluate n _ (P o) (schurVector ℚ n _ (i o))) =
        ∏o,∑i : Shapes n (k.val o).val,
          (schurBasis h hb ht ℚ n _).repr (p o) i •
            localEvaluate n _ (P o) (schurVector ℚ n _ i) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Algebra.smul_def,map_prod,Finset.prod_mul_distrib]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro o _
        have he := congrArg (localEvaluate n _ (P o))
          ((schurBasis h hb ht ℚ n _).sum_repr (p o))
        simpa only [map_sum,map_smul,schurBasis_apply] using he
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    rw [basis_repr_product_off h hb ht ℚ w n N hw k p ⟨j,i⟩ hj,zero_smul]
  · simp

variable (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hdual in
theorem localEvaluate_schur (d : ℕ) (hd : d≤n) (Q : ℕ → A) (i : Shapes n d) :
    localEvaluate n d Q (schurVector ℚ n d i) =
      FiniteNewtonDeterminantR3.diagramExpression Q (PartitionShapeEquivalenceR3.diagram i) := by
  have hv : (schurVector ℚ n d i).val =
      FiniteJacobiTrudiR3.schur (Fin n) ℚ (PartitionShapeEquivalenceR3.diagram i) :=
    PartitionShapeLabelsR3.schurVector_eq i ℚ
  have hc : (PartitionShapeEquivalenceR3.diagram i).card≤n := by
    rw [PartitionShapeEquivalenceR3.diagram_card]
    exact hd
  have he : (⟨(schurVector ℚ n d i).val,(schurVector ℚ n d i).property.2⟩ :
      symmetricSubalgebra (Fin n) ℚ) =
      FiniteSymmetricNewtonEvaluationR6.diagram n (PartitionShapeEquivalenceR3.diagram i) := by
    apply Subtype.ext
    exact hv.trans (FiniteSchurOmegaAdamsR6.positiveNewton_eq_schur
      h hb ht homega hdual n _ hc).symm
  simp only [localEvaluate,LinearMap.coe_mk,AddHom.coe_mk]
  rw [he,FiniteSymmetricNewtonEvaluationR6.evaluate_diagram n Q _ hc]

include homega hdual in
theorem evaluate_newton_expansion (hN : N≤n)
    (p : MultialphabetSymmetricCoordinatesR3.space ℚ w n N) :
    evaluate h hb ht w n N hw P p =
      ∑i : Index w n N, (basis h hb ht ℚ w n N hw).repr p i •
        ∏o,FiniteNewtonDeterminantR3.diagramExpression (P o)
          (PartitionShapeEquivalenceR3.diagram (i.2 o)) := by
  rw [evaluate_expansion]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.prod_congr rfl
  intro o _
  exact localEvaluate_schur h hb ht n homega hdual (i.1.val o).val
    ((Nat.le_of_lt_succ (i.1.val o).isLt).trans hN) (P o) (i.2 o)

end Feit.MultialphabetNewtonEvaluationR6
