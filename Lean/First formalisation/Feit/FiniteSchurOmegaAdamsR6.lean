import Feit.FiniteSchurOmegaInputR6
import Feit.FiniteNewtonAdamsUniversalR6
import Feit.FiniteNewtonSymmetricVectorsR6
import Feit.FiniteSignedAdamsSchurR6

/-! Actual rational omega identities for bounded Newton/Adams products.
The exact registered positive-degree power-sum input is applied to the
constructed rational formal product. Degree zero is already proved.
Signed dual Jacobi--Trudi and the constructed involution then identify the
positive Newton expression with the literal Schur polynomial in stable degree.
No product compatibility or Schur coefficient is supplied as an input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSchurOmegaAdamsR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3
open FiniteSchurTransposeR6 FiniteSchurOmegaInputR6
open FiniteNewtonAdamsUniversalR6 FiniteNewtonSymmetricVectorsR6
open FiniteNewtonDeterminantR3 FiniteJacobiTrudiR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (homega : PowerSumOmegaInput h hb ht)

include homega in
theorem omega_evaluation (n d : ℕ) (hdn : d ≤ n)
    (P : MvPolynomial (Fin d) ℚ)
    (hP : P.IsWeightedHomogeneous (fun i => i.val+1) d)
    (p q : space ℚ n d) (hp : p.val = powerEvaluation n d P)
    (hq : q.val = signedPowerEvaluation n d P) :
    schurTranspose h hb ht ℚ n d hdn p = q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact omega_degree_zero h hb ht n P p q hp hq
  · exact homega n d hd hdn P hP p q hp hq

include homega in
theorem omega_adamsProductVector {O : Type*} [Fintype O]
    (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hdn : ∑ o, w o*(mu o).card ≤ n) :
    schurTranspose h hb ht ℚ n (∑ o, w o*(mu o).card) hdn
      (adamsProductVector ℚ n w mu) = signedAdamsProductVector ℚ n w mu := by
  let D := ∑ o, w o*(mu o).card
  apply omega_evaluation h hb ht homega n D hdn (formalProduct D w mu)
    (formalProduct_weighted D w mu)
  · change (∏ o, diagramExpression (fun j => psum (Fin n) ℚ (w o*j)) (mu o)) =
      powerSubstitution ℚ n D (formalProduct D w mu)
    exact (powerSubstitution_formalProduct ℚ n D w hw mu le_rfl).symm
  · change (∏ o, diagramExpression
        (fun j => (-1 : ℚ)^(w o*j-1) • psum (Fin n) ℚ (w o*j)) (mu o)) =
      signedPowerSubstitution ℚ n D (formalProduct D w mu)
    exact (signedPowerSubstitution_formalProduct ℚ n D w hw mu le_rfl).symm

include homega in
theorem omega_signedAdamsProductVector {O : Type*} [Fintype O]
    (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hdn : ∑ o, w o*(mu o).card ≤ n) :
    schurTranspose h hb ht ℚ n (∑ o, w o*(mu o).card) hdn
      (signedAdamsProductVector ℚ n w mu) = adamsProductVector ℚ n w mu := by
  rw [← omega_adamsProductVector h hb ht homega n w hw mu hdn]
  exact schurTranspose_involutive h hb ht ℚ n _ hdn _

theorem schurVector_partition_val (R : Type*) [CommRing R]
    (n d : ℕ) (hdn : d ≤ n) (mu : PartitionOf d) :
    (schurVector R n d ((allEquiv n d hdn).symm mu)).val = schur (Fin n) R mu.val := by
  change jacobiTrudi (Fin n) R (fun i : Fin n => mu.val.rowLen i.val) = _
  exact FiniteSchurPaddingR3.jacobiTrudi_rows_eq_schur (Fin n) R mu.val n
    ((colLen_le_card mu.val 0).trans (mu.property.le.trans hdn))

variable (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hdual in
theorem positiveNewton_eq_schur (n : ℕ) (mu : YoungDiagram) (hmu : mu.card ≤ n) :
    diagramExpression (psum (Fin n) ℚ) mu = schur (Fin n) ℚ mu := by
  let lam : PartitionOf mu.card := ⟨mu, rfl⟩
  let p : space ℚ n mu.card := ⟨diagramExpression (psum (Fin n) ℚ) mu, by
    constructor
    · change (diagramExpression (psum (Fin n) ℚ) mu).IsHomogeneous mu.card
      simpa only [one_mul] using diagram_homogeneous ℚ n 1 (psum (Fin n) ℚ)
        (fun j => by simpa only [one_mul] using psum_homogeneous ℚ n j) mu
    · exact diagram_symmetric ℚ n _ (fun j => psum_isSymmetric (Fin n) ℚ j) mu⟩
  let q := schurVector ℚ n mu.card ((allEquiv n mu.card hmu).symm (partitionTranspose lam))
  have hp : p.val = powerEvaluation n mu.card (formalDiagram mu.card 1 mu) := by
    change diagramExpression (psum (Fin n) ℚ) mu =
      powerSubstitution ℚ n mu.card (formalDiagram mu.card 1 mu)
    rw [powerSubstitution_formalDiagram ℚ n mu.card 1 (by omega) mu (by simp)]
    simp only [one_mul]
  have hq : q.val = signedPowerEvaluation n mu.card (formalDiagram mu.card 1 mu) := by
    change (schurVector ℚ n mu.card
      ((allEquiv n mu.card hmu).symm (partitionTranspose lam))).val =
      signedPowerSubstitution ℚ n mu.card (formalDiagram mu.card 1 mu)
    rw [schurVector_partition_val,
      signedPowerSubstitution_formalDiagram ℚ n mu.card 1 (by omega) mu (by simp)]
    simp only [one_mul, partitionTranspose_val]
    exact (FiniteDualJacobiTrudiInputR6.signedNewton_eq_schur_transpose
      (Fin n) ℚ hdual mu).symm
  have he := omega_evaluation h hb ht homega n mu.card hmu
    (formalDiagram mu.card 1 mu)
    (by simpa only [one_mul] using formalDiagram_weighted mu.card 1 mu) p q hp hq
  have hinv : p = schurVector ℚ n mu.card ((allEquiv n mu.card hmu).symm lam) := by
    calc
      p = schurTranspose h hb ht ℚ n mu.card hmu
          (schurTranspose h hb ht ℚ n mu.card hmu p) :=
        (schurTranspose_involutive h hb ht ℚ n mu.card hmu p).symm
      _ = schurTranspose h hb ht ℚ n mu.card hmu q := congrArg _ he
      _ = _ := by
        dsimp only [q]
        rw [schurTranspose_partition, partitionTranspose_involutive]
  have hv := congrArg Subtype.val hinv
  rw [schurVector_partition_val] at hv
  exact hv

include homega hdual in
theorem positiveAdams_eq_schur (n w : ℕ) (mu : YoungDiagram) (hmu : mu.card ≤ n) :
    diagramExpression (fun j => psum (Fin n) ℚ (w*j)) mu =
      MvPolynomial.expand w (schur (Fin n) ℚ mu) := by
  have he := map_diagramExpression
    ((MvPolynomial.expand w (σ:=Fin n) (R:=ℚ)).restrictScalars ℚ)
    (psum (Fin n) ℚ) mu
  change MvPolynomial.expand w (diagramExpression (psum (Fin n) ℚ) mu) =
    diagramExpression (fun j => MvPolynomial.expand w (psum (Fin n) ℚ j)) mu at he
  rw [positiveNewton_eq_schur h hb ht homega hdual n mu hmu] at he
  simpa only [FiniteSignedAdamsSchurR6.expand_psum] using he.symm

include homega hdual in
theorem adamsProductVector_val_schur {O : Type*} [Fintype O]
    (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hdn : ∑ o, w o*(mu o).card ≤ n) :
    (adamsProductVector ℚ n w mu).val =
      ∏ o, MvPolynomial.expand (w o) (schur (Fin n) ℚ (mu o)) := by
  apply Finset.prod_congr rfl
  intro o _
  apply positiveAdams_eq_schur h hb ht homega hdual n (w o) (mu o)
  calc
    (mu o).card ≤ w o*(mu o).card := Nat.le_mul_of_pos_left _ (hw o)
    _ ≤ ∑ o, w o*(mu o).card := Finset.single_le_sum
      (fun o _ => Nat.zero_le (w o*(mu o).card)) (Finset.mem_univ o)
    _ ≤ n := hdn

include homega hdual in
theorem omega_signed_product_val {O : Type*} [Fintype O]
    (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o) (mu : O → YoungDiagram)
    (hdn : ∑ o, w o*(mu o).card ≤ n)
    (q : space ℚ n (∑ o, w o*(mu o).card))
    (hq : q.val = ∏ o, diagramExpression
      (fun j => (-1 : ℚ)^(w o*j-1) • psum (Fin n) ℚ (w o*j)) (mu o)) :
    (schurTranspose h hb ht ℚ n _ hdn q).val =
      ∏ o, MvPolynomial.expand (w o) (schur (Fin n) ℚ (mu o)) := by
  have he : q = signedAdamsProductVector ℚ n w mu := Subtype.ext hq
  rw [he, omega_signedAdamsProductVector h hb ht homega n w hw mu hdn,
    adamsProductVector_val_schur h hb ht homega hdual n w hw mu hdn]

end Feit.FiniteSchurOmegaAdamsR6
