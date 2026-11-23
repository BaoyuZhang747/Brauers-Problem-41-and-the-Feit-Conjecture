import Feit.FinitePowerMonomialPartitionR8
import Feit.FiniteNewtonAdamsUniversalR6
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The literal rational Newton/Jacobi--Trudi expression is in the span of
positive power products indexed by actual partitions of the same size.
Every partition is constructed from an actual monomial of the universal
Newton polynomial; no symmetric-group character or expansion input is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteNewtonProfileSpanR8
open MvPolynomial FiniteNewtonDeterminantR3 PartitionJordanStringsR3
open FiniteNewtonAdamsUniversalR6

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def rowProduct (P : ℕ → A) {d : ℕ} (nu : PartitionOf d) : A :=
  ∏ i : Row nu.val, P (lengths nu.val i)

theorem evaluate_formalDiagram (P : ℕ → A) (mu : YoungDiagram) :
    aeval (fun i : Fin mu.card => P (i.val+1)) (formalDiagram mu.card 1 mu) =
      diagramExpression P mu := by
  rw [formalDiagram, map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hle
  simp only [one_mul]
  rw [formalPower, dif_pos ⟨by omega, hle⟩, aeval_X]
  simp only [Nat.sub_add_cancel hj]

theorem support_degree (mu : YoungDiagram) (m : Fin mu.card →₀ ℕ)
    (hm : m ∈ (formalDiagram mu.card 1 mu).support) :
    (∑ i : Fin mu.card, m i * (i.val+1)) = mu.card := by
  have hw := formalDiagram_weighted mu.card 1 mu
  simp only [one_mul] at hw
  by_contra he
  apply (mem_support_iff.mp hm)
  apply hw.coeff_eq_zero m
  simpa only [Finsupp.weight_eq_sum, smul_eq_mul] using he

theorem diagram_mem_span (P : ℕ → A) (mu : YoungDiagram) :
    diagramExpression P mu ∈ Submodule.span ℚ
      (Set.range (rowProduct P (d := mu.card))) := by
  rw [← evaluate_formalDiagram P mu]
  change eval₂ (algebraMap ℚ A) (fun i : Fin mu.card => P (i.val+1))
    (formalDiagram mu.card 1 mu) ∈ _
  rw [eval₂_eq']
  apply Submodule.sum_mem
  intro m hm
  let nu := FinitePowerMonomialPartitionR8.partition mu.card m mu.card
    (support_degree mu m hm)
  have hp : (∏ i : Fin mu.card, P (i.val+1)^m i) ∈
      Submodule.span ℚ (Set.range (rowProduct P (d := mu.card))) := by
    rw [← FinitePowerMonomialPartitionR8.partition_product mu.card m mu.card
      (support_degree mu m hm) P]
    exact Submodule.subset_span ⟨nu,rfl⟩
  simpa only [Algebra.smul_def] using
    (Submodule.span ℚ (Set.range (rowProduct P (d := mu.card)))).smul_mem
      (coeff m (formalDiagram mu.card 1 mu)) hp

theorem exists_expansion (P : ℕ → A) (mu : YoungDiagram) :
    ∃ c : PartitionOf mu.card → ℚ,
      (∑ nu, c nu • rowProduct P nu) = diagramExpression P mu :=
  (Submodule.mem_span_range_iff_exists_fun ℚ).mp (diagram_mem_span P mu)

end Feit.FiniteNewtonProfileSpanR8
