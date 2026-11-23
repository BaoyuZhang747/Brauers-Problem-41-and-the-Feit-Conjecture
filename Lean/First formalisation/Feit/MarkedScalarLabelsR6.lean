import Feit.MarkedPointPartitionLabelsR6
import Feit.ScalarLabelPointExtensionR6

/-! Mark every actual scalar-orbit occurrence of the chosen Young diagram.
The outside and middle ranks and their actual bounded scalar labels are
constructed in the original finite torus. Their full scalar point functions
reconstruct the original label exactly. For the unitary Levi the outside
point function will additionally be descended under squared Frobenius;
the present same-Frobenius outside label is geometric data, not a GU factor.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedScalarLabelsR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 SourceScalarDualOrbitsR5
open YoungDiagramRemovableDominoR6

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus φ d)] (Λ μ : YoungDiagram) (lam : ScalarLabels L φ d n)

def torusLabel : fixedTorus φ d → YoungDiagram :=
  FinitePointPartitionLabelsR6.points (torusAutomorphism φ d).toEquiv lam

def outsideRank : ℕ := MarkedPointPartitionLabelsR6.outsideRank (torusLabel L φ d n lam) Λ
def middleRank : ℕ := MarkedPointPartitionLabelsR6.middleRank (torusLabel L φ d n lam) Λ μ

def outsideLabels : ScalarLabels L φ d (outsideRank L φ d n Λ lam) :=
  FinitePointPartitionLabelsR6.labels (torusAutomorphism φ d).toEquiv
    (MarkedPointPartitionLabelsR6.outside (torusLabel L φ d n lam) Λ)
    (MarkedPointPartitionLabelsR6.outside_invariant _ Λ (torusAutomorphism φ d).toEquiv
      (FinitePointPartitionLabelsR6.points_invariant _ lam))

def middleLabels : ScalarLabels L φ d (middleRank L φ d n Λ μ lam) :=
  FinitePointPartitionLabelsR6.labels (torusAutomorphism φ d).toEquiv
    (MarkedPointPartitionLabelsR6.middle (torusLabel L φ d n lam) Λ μ)
    (MarkedPointPartitionLabelsR6.middle_invariant _ Λ μ (torusAutomorphism φ d).toEquiv
      (FinitePointPartitionLabelsR6.points_invariant _ lam))

theorem rank_balance (hdom : RemovableDomino Λ μ) :
    n=2*outsideRank L φ d n Λ lam+middleRank L φ d n Λ μ lam := by
  exact (FinitePointPartitionLabelsR6.points_sum (torusAutomorphism φ d).toEquiv lam).symm.trans
    (MarkedPointPartitionLabelsR6.rank_balance (torusLabel L φ d n lam) Λ μ hdom)

theorem outsideRank_pos (hocc : ∃o,lam.val o=Λ) : 0<outsideRank L φ d n Λ lam := by
  apply MarkedPointPartitionLabelsR6.outsideRank_pos
  obtain ⟨o,ho⟩ := hocc
  refine ⟨o.val.out,?_⟩
  change FinitePointPartitionLabelsR6.extend _ lam (Quotient.mk _ o.val.out)=Λ
  rw [Quotient.out_eq,FinitePointPartitionLabelsR6.extend_apply,ho]

theorem outsideRank_le (hdom : RemovableDomino Λ μ) : outsideRank L φ d n Λ lam≤n := by
  have h := rank_balance L φ d n Λ μ lam hdom
  omega

theorem middleRank_le (hdom : RemovableDomino Λ μ) : middleRank L φ d n Λ μ lam≤n := by
  have h := rank_balance L φ d n Λ μ lam hdom
  omega

theorem chosen_ne_bot (hdom : RemovableDomino Λ μ) : Λ≠⊥ := by
  intro h
  have hc := hdom.card_add_two
  rw [h] at hc
  have hz : (⊥:YoungDiagram).card=0 := rfl
  rw [hz] at hc
  omega

theorem outside_points :
    FinitePointPartitionLabelsR6.points (torusAutomorphism φ d).toEquiv
      (outsideLabels L φ d n Λ lam)=
      MarkedPointPartitionLabelsR6.outside (torusLabel L φ d n lam) Λ :=
  FinitePointPartitionLabelsR6.points_labels _ _ _

theorem middle_points :
    FinitePointPartitionLabelsR6.points (torusAutomorphism φ d).toEquiv
      (middleLabels L φ d n Λ μ lam)=
      MarkedPointPartitionLabelsR6.middle (torusLabel L φ d n lam) Λ μ :=
  FinitePointPartitionLabelsR6.points_labels _ _ _

theorem outside_full_points (hdom : RemovableDomino Λ μ) :
    ScalarLabelPointExtensionR6.pointLabel L φ d _ (outsideLabels L φ d n Λ lam)=
      MarkedPointPartitionLabelsR6.outside (ScalarLabelPointExtensionR6.pointLabel L φ d n lam) Λ := by
  funext x
  by_cases hx : x∈fixedTorus φ d
  · let y : fixedTorus φ d := ⟨x,hx⟩
    change ScalarLabelPointExtensionR6.pointLabel L φ d _ (outsideLabels L φ d n Λ lam) y.val=_
    rw [ScalarLabelPointExtensionR6.pointLabel_apply,outside_points]
    simp only [MarkedPointPartitionLabelsR6.outside]
    have he := ScalarLabelPointExtensionR6.pointLabel_apply L φ d n lam y
    change ScalarLabelPointExtensionR6.pointLabel L φ d n lam x=torusLabel L φ d n lam y at he
    rw [he]
  · rw [ScalarLabelPointExtensionR6.pointLabel_outside L φ d _ _ x hx]
    simp only [MarkedPointPartitionLabelsR6.outside,
      ScalarLabelPointExtensionR6.pointLabel_outside L φ d n lam x hx]
    rw [if_neg (Ne.symm (chosen_ne_bot Λ μ hdom))]

theorem middle_full_points (hdom : RemovableDomino Λ μ) :
    ScalarLabelPointExtensionR6.pointLabel L φ d _ (middleLabels L φ d n Λ μ lam)=
      MarkedPointPartitionLabelsR6.middle (ScalarLabelPointExtensionR6.pointLabel L φ d n lam) Λ μ := by
  funext x
  by_cases hx : x∈fixedTorus φ d
  · let y : fixedTorus φ d := ⟨x,hx⟩
    change ScalarLabelPointExtensionR6.pointLabel L φ d _ (middleLabels L φ d n Λ μ lam) y.val=_
    rw [ScalarLabelPointExtensionR6.pointLabel_apply,middle_points]
    simp only [MarkedPointPartitionLabelsR6.middle]
    have he := ScalarLabelPointExtensionR6.pointLabel_apply L φ d n lam y
    change ScalarLabelPointExtensionR6.pointLabel L φ d n lam x=torusLabel L φ d n lam y at he
    rw [he]
  · rw [ScalarLabelPointExtensionR6.pointLabel_outside L φ d _ _ x hx]
    simp only [MarkedPointPartitionLabelsR6.middle,
      ScalarLabelPointExtensionR6.pointLabel_outside L φ d n lam x hx]
    rw [if_neg (Ne.symm (chosen_ne_bot Λ μ hdom))]

theorem reconstruction_iff (hdom : RemovableDomino Λ μ) (nu : ScalarLabels L φ d n) :
    lam=nu ↔
      ScalarLabelPointExtensionR6.pointLabel L φ d _ (outsideLabels L φ d n Λ lam)=
        ScalarLabelPointExtensionR6.pointLabel L φ d _ (outsideLabels L φ d n Λ nu) ∧
      ScalarLabelPointExtensionR6.pointLabel L φ d _ (middleLabels L φ d n Λ μ lam)=
        ScalarLabelPointExtensionR6.pointLabel L φ d _ (middleLabels L φ d n Λ μ nu) := by
  rw [outside_full_points L φ d n Λ μ lam hdom,outside_full_points L φ d n Λ μ nu hdom,
    middle_full_points L φ d n Λ μ lam hdom,middle_full_points L φ d n Λ μ nu hdom,
    ← MarkedPointPartitionLabelsR6.reconstruction_iff]
  exact (ScalarLabelPointExtensionR6.pointLabel_injective L φ d n).eq_iff.symm

end Feit.MarkedScalarLabelsR6
