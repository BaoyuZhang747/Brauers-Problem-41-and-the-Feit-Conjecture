import Feit.FiniteNewtonProfileSpanR8

/-! Finite multiplication of the proved local Newton profile expansions.
The actual profile preserves each local size independently. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteNewtonProductProfilesR8
open FiniteNewtonDeterminantR3 FiniteNewtonProfileSpanR8 PartitionJordanStringsR3

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem local_expansion (P : ℕ → A) (mu : YoungDiagram) (d : ℕ)
    (hd : mu.card = d) :
    ∃ c : PartitionOf d → ℚ,
      (∑ nu, c nu • rowProduct P nu) = diagramExpression P mu := by
  subst d
  exact exists_expansion P mu

theorem product_expansion {O : Type*} [Fintype O]
    (P : O → ℕ → A) (mu : O → YoungDiagram) (d : O → ℕ)
    (hd : ∀ o, (mu o).card = d o) :
    ∃ c : ((o : O) → PartitionOf (d o)) → ℚ,
      (∑ gamma, c gamma • ∏ o, rowProduct (P o) (gamma o)) =
        ∏ o, diagramExpression (P o) (mu o) := by
  choose c hc using fun o => local_expansion (P o) (mu o) (d o) (hd o)
  refine ⟨fun gamma => ∏ o, c o (gamma o), ?_⟩
  calc
    _ = ∑ gamma : (o : O) → PartitionOf (d o),
        ∏ o, c o (gamma o) • rowProduct (P o) (gamma o) := by
      apply Finset.sum_congr rfl
      intro gamma _
      simp only [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]
    _ = ∏ o, ∑ nu : PartitionOf (d o), c o nu • rowProduct (P o) nu :=
      (Fintype.prod_sum (fun o nu => c o nu • rowProduct (P o) nu)).symm
    _ = _ := Finset.prod_congr rfl (fun o _ => hc o)

end Feit.FiniteNewtonProductProfilesR8
