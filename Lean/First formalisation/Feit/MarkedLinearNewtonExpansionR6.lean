import Feit.MultialphabetNewtonEvaluationR6
import Feit.MarkedLinearOrbitPolynomialR6

/-! The literal marked three-factor Schur polynomial is transported through
the constructed symmetric/Newton algebra maps. Its full finite expansion
therefore holds for arbitrary actual power families in a rational algebra.
In particular these may be the original Fourier powers; no equality of
coefficients or characters is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedLinearNewtonExpansionR6
open MvPolynomial FiniteNewtonDeterminantR3 FiniteJacobiTrudiR3
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 MarkedSquareOrbitVectorsR6
open PartitionShapeEquivalenceR3 YoungDiagramRemovableDominoR6

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem newton_oneBox (Q : ℕ → A) : diagramExpression Q oneBox=Q 1 := by
  have hh : oneBox.colLen 0=1 := by
    rw [← YoungDiagram.rowLen_transpose]
    simp [oneBox,StaircaseYoungDiagramsR2.staircase_rowLen]
  unfold diagramExpression
  rw [hh]
  unfold determinant
  rw [Matrix.det_fin_one]
  simp [FiniteNewtonDeterminantR3.matrix,oneBox,signedComplete,complete_succ]

theorem newton_bottom (Q : ℕ → A) : diagramExpression Q ⊥=1 := by
  have hh : (⊥ : YoungDiagram).colLen 0=0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact YoungDiagram.notMem_bot (0,0) (YoungDiagram.mem_iff_lt_colLen.mpr h)
  unfold diagramExpression
  rw [hh]
  exact Matrix.det_fin_zero

def schurElement (n : ℕ) (μ : YoungDiagram) : symmetricSubalgebra (Fin n) ℚ :=
  ⟨schur (Fin n) ℚ μ,schur_isSymmetric _ _ _⟩

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hdual in
theorem evaluate_schur (n : ℕ) (Q : ℕ → A) (μ : YoungDiagram) (hμ : μ.card≤n) :
    FiniteSymmetricNewtonEvaluationR6.evaluate n Q (schurElement n μ)=
      diagramExpression Q μ := by
  have he : schurElement n μ=FiniteSymmetricNewtonEvaluationR6.diagram n μ := by
    apply Subtype.ext
    exact (FiniteSchurOmegaAdamsR6.positiveNewton_eq_schur h hb ht homega hdual n μ hμ).symm
  rw [he,FiniteSymmetricNewtonEvaluationR6.evaluate_diagram n Q μ hμ]

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
variable (P : X → YoungDiagram) (hP : ∀x,P (f x)=P x)
  (Λ μ : YoungDiagram) (hdom : RemovableDomino Λ μ) (n : ℕ)
  (hn : rank f P hP≤n) (Q : Orbits f → ℕ → A)

def newtonProduct : A :=
  (∏o,diagramExpression (Q o)
    (descend f (outside P Λ) (outside_invariant P Λ f hP) o).transpose) *
  (∏o,diagramExpression (Q o)
    (descend f (middle P Λ μ) (middle_invariant P Λ μ f hP) o).transpose) *
  (∏o,diagramExpression (Q o)
    (descend f (outside P Λ) (outside_invariant P Λ f hP) o).transpose)

include homega hdual hn in
theorem evaluate_local (o : Orbits f) :
    MultialphabetNewtonEvaluationR6.localEvaluate n _ (Q o)
      (MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o) =
      if descend f P hP o=Λ then (Q o 1)^2*diagramExpression (Q o) μ.transpose
      else diagramExpression (Q o) (descend f P hP o).transpose := by
  have hd : (descend f P hP o).card≤n := (degree_le_rank f P hP o).trans hn
  by_cases hm : descend f P hP o=Λ
  · have hμ : μ.transpose.card≤n := by
      rw [card_transpose]
      have hc := hdom.card_add_two
      rw [hm] at hd
      omega
    have h1 : 1≤n := by
      have hc := hdom.card_add_two
      rw [hm] at hd
      omega
    have he : (⟨(MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o).val,
        (MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o).property.2⟩ :
        symmetricSubalgebra (Fin n) ℚ) =
        (FiniteSymmetricNewtonEvaluationR6.power n 1)^2*schurElement n μ.transpose := by
      apply Subtype.ext
      simp [MarkedLinearOrbitPolynomialR6.localVector,MarkedLinearOrbitPolynomialR6.localPolynomial,
        hm,FiniteSymmetricNewtonEvaluationR6.power,schurElement]
    change FiniteSymmetricNewtonEvaluationR6.evaluate n (Q o) _ = _
    rw [he,map_mul,map_pow,FiniteSymmetricNewtonEvaluationR6.evaluate_power n (Q o) 1
      (by omega) h1,evaluate_schur h hb ht homega hdual n (Q o) _ hμ,if_pos hm]
  · have he : (⟨(MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o).val,
        (MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o).property.2⟩ :
        symmetricSubalgebra (Fin n) ℚ) = schurElement n (descend f P hP o).transpose := by
      apply Subtype.ext
      simp [MarkedLinearOrbitPolynomialR6.localVector,MarkedLinearOrbitPolynomialR6.localPolynomial,
        hm,schurElement]
    change FiniteSymmetricNewtonEvaluationR6.evaluate n (Q o) _ = _
    rw [he,evaluate_schur h hb ht homega hdual n (Q o) _ (by simpa only [card_transpose] using hd),
      if_neg hm]

include homega hdual hn in
theorem evaluate_vector :
    MultialphabetNewtonEvaluationR6.evaluate h hb ht (orbitDegree f) n (rank f P hP)
      (orbitDegree_pos f) Q (MarkedLinearOrbitPolynomialR6.vector f P hP Λ μ ℚ n hdom) =
        newtonProduct f P hP Λ μ Q := by
  rw [MarkedLinearOrbitPolynomialR6.vector,MultialphabetNewtonEvaluationR6.evaluate_product]
  unfold newtonProduct
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro o _
  change MultialphabetNewtonEvaluationR6.localEvaluate n (descend f P hP o).card (Q o)
    (MarkedLinearOrbitPolynomialR6.localVector f P hP Λ μ ℚ n hdom o) = _
  rw [evaluate_local h hb ht homega hdual f P hP Λ μ hdom n hn Q o,
    MarkedLinearOrbitPolynomialR6.outside_descend f P hP Λ o,
    MarkedSquareOrbitTensorR6.middle_descend f P hP Λ μ o]
  by_cases hm : descend f P hP o=Λ
  · simp only [hm,ite_true,MarkedSquareOrbitPolynomialR6.oneBox_transpose,newton_oneBox]
    ring
  · have hz : (⊥ : YoungDiagram).transpose=⊥ := by ext x; simp
    simp only [if_neg hm,hz,newton_bottom,one_mul,mul_one]

include homega hdual hn in
theorem expansion : newtonProduct f P hP Λ μ Q =
    ∑i : MultialphabetSchurBasisR6.Index (orbitDegree f) n (rank f P hP),
      (MultialphabetSchurBasisR6.basis h hb ht ℚ (orbitDegree f) n (rank f P hP)
        (orbitDegree_pos f)).repr (MarkedLinearOrbitPolynomialR6.vector f P hP Λ μ ℚ n hdom) i •
      ∏o,diagramExpression (Q o) (PartitionShapeEquivalenceR3.diagram (i.2 o)) := by
  rw [← evaluate_vector h hb ht homega hdual f P hP Λ μ hdom n hn Q]
  exact MultialphabetNewtonEvaluationR6.evaluate_newton_expansion
    h hb ht (orbitDegree f) n (rank f P hP) (orbitDegree_pos f) Q homega hdual hn _

end Feit.MarkedLinearNewtonExpansionR6
