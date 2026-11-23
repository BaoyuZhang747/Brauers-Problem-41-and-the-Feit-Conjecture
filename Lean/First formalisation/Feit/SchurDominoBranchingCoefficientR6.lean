import Feit.YoungDiagramTwoBoxBranchingR6
import Feit.FiniteSchurOmegaAdamsR6

/-! Genuine finite Schur coordinates of the literal coefficient in two
distinct added letters. For an actual removable domino the coordinate at
the lower partition is one, because its actual corner-removal path is unique.
The existing universal symmetric-function inputs remain explicit. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SchurDominoBranchingCoefficientR6
open YoungDiagramTwoBoxBranchingR6 YoungDiagramRemovableDominoR6
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3 FiniteSchurTransposeR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 FiniteJacobiTrudiR3
open FiniteSchurOmegaAdamsR6 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3

def lowerShape (n : ℕ) (Λ : YoungDiagram) (hn : Λ.card-2≤n) (p : Paths Λ) :
    Shapes n (Λ.card-2) :=
  (allEquiv n (Λ.card-2) hn).symm ⟨terminal Λ p,by have := terminal_card Λ p; omega⟩

theorem lowerShape_diagram (n : ℕ) (Λ : YoungDiagram) (hn : Λ.card-2≤n) (p : Paths Λ) :
    diagram (lowerShape n Λ hn p)=terminal Λ p :=
  congrArg Subtype.val ((allEquiv n (Λ.card-2) hn).apply_symm_apply _)

def twoboxVector (n : ℕ) (Λ : YoungDiagram) (hn : Λ.card-2≤n) : space ℚ n (Λ.card-2) :=
  ∑ p : Paths Λ, schurVector ℚ n (Λ.card-2) (lowerShape n Λ hn p)

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include h hb ht homega hdual in
theorem twoboxVector_val (n : ℕ) (Λ : YoungDiagram) (hn : Λ.card-2≤n) :
    (twoboxVector n Λ hn).val=
      ((diagramExpression (oneLetter (oneLetter (MvPolynomial.psum (Fin n) ℚ))) Λ).coeff 1).coeff 1 := by
  rw [diagram_twobox]
  change (∑ p : Paths Λ, schurVector ℚ n (Λ.card-2) (lowerShape n Λ hn p)).val=_
  rw [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact (schurVector_partition_val ℚ n (Λ.card-2) hn
    (⟨terminal Λ p,by have := terminal_card Λ p; omega⟩ : PartitionOf (Λ.card-2))).trans
    (positiveNewton_eq_schur h hb ht homega hdual n (terminal Λ p)
      (by have := terminal_card Λ p; omega)).symm

include h hb ht in
theorem coefficient_one (n : ℕ) (Λ μ : YoungDiagram) (hn : Λ.card-2≤n)
    (hdom : RemovableDomino Λ μ) :
    (schurBasis h hb ht ℚ n (Λ.card-2)).repr (twoboxVector n Λ hn)
      ((allEquiv n (Λ.card-2) hn).symm ⟨μ,by have := hdom.card_add_two; omega⟩)=1 := by
  let target : Shapes n (Λ.card-2) :=
    (allEquiv n (Λ.card-2) hn).symm ⟨μ,by have := hdom.card_add_two; omega⟩
  obtain ⟨p,hp,huniq⟩ := exists_unique_path_domino hdom
  have hshape : lowerShape n Λ hn p=target := by
    exact congrArg (allEquiv n (Λ.card-2) hn).symm (Subtype.ext hp)
  have htarget : diagram target=μ :=
    congrArg Subtype.val ((allEquiv n (Λ.card-2) hn).apply_symm_apply _)
  change (schurBasis h hb ht ℚ n (Λ.card-2)).repr (twoboxVector n Λ hn) target=1
  rw [twoboxVector,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · rw [hshape,← schurBasis_apply h hb ht ℚ n (Λ.card-2) target,
      Module.Basis.repr_self]
    simp
  · intro q _ hqp
    have hne : lowerShape n Λ hn q≠target := by
      intro he
      have hq : terminal Λ q=μ := (lowerShape_diagram n Λ hn q).symm.trans
        ((congrArg diagram he).trans htarget)
      exact hqp (huniq q hq)
    rw [← schurBasis_apply h hb ht ℚ n (Λ.card-2) (lowerShape n Λ hn q),
      Module.Basis.repr_self]
    simp [Ne.symm hne]
  · simp

include h hb ht homega hdual in
theorem actual_coefficient_one (n : ℕ) (Λ μ : YoungDiagram) (hn : Λ.card-2≤n)
    (hdom : RemovableDomino Λ μ) :
    ∃v : space ℚ n (Λ.card-2),
      v.val=((diagramExpression (oneLetter (oneLetter (MvPolynomial.psum (Fin n) ℚ))) Λ).coeff 1).coeff 1 ∧
      (schurBasis h hb ht ℚ n (Λ.card-2)).repr v
        ((allEquiv n (Λ.card-2) hn).symm ⟨μ,by have := hdom.card_add_two; omega⟩)=1 :=
  ⟨twoboxVector n Λ hn,twoboxVector_val h hb ht homega hdual n Λ hn,
    coefficient_one h hb ht n Λ μ hn hdom⟩

end Feit.SchurDominoBranchingCoefficientR6
