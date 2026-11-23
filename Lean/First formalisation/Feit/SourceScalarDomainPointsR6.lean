import Feit.SourceScalarDomainLabelsR6
import Feit.ScalarLabelPointExtensionR6
import Feit.MarkedPointPartitionLabelsR6

/-! Domain covariance of the actual full scalar point-label function.
The zero extension is transported as well as the finite torus support.
Every occurrence of the marked diagram therefore transforms literally;
no character or Harish--Chandra comparison is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.SourceScalarDomainPointsR6
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3
open SourceScalarDualOrbitsR5 SourceScalarDomainLabelsR6
open FiniteTorusDomainActionR6 PermutationSquareOrbitEquivR6
open FinitePointPartitionLabelsR6 ScalarLabelPointExtensionR6

variable (L : Type*) [Field L] (φ a : MulAut Lˣ) (hc : Commute φ a)
  (d n : ℕ) [Finite (fixedTorus φ d)]

theorem extend_domain (lam : ScalarLabels L φ d n)
    (o : Orbits (torusAutomorphism φ d).toEquiv) :
    extend (torusAutomorphism φ d).toEquiv (scalarLabelDomain φ a hc d n lam)
      (orbitMap (torusAutomorphism φ d).toEquiv (torusEquiv φ a hc d).symm.toEquiv
        (commute_equiv _ _ (torus_inverse_commute φ a hc d)) o) =
      extend (torusAutomorphism φ d).toEquiv lam o := by
  unfold extend
  have he := orbit_degree_map (torusAutomorphism φ d).toEquiv
    (torusEquiv φ a hc d).symm.toEquiv
    (commute_equiv _ _ (torus_inverse_commute φ a hc d)) o
  by_cases ho : 0 < orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o ≤ n
  · simp only [he, dif_pos ho]
    exact scalarLabelDomain_apply φ a hc d n lam ⟨o,ho⟩
  · simp only [he, dif_neg ho]

theorem points_domain (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    points (torusAutomorphism φ d).toEquiv (scalarLabelDomain φ a hc d n lam)
      ((torusEquiv φ a hc d).symm x) =
      points (torusAutomorphism φ d).toEquiv lam x :=
  extend_domain L φ a hc d n lam (Quotient.mk _ x)

theorem pointLabel_domain (lam : ScalarLabels L φ d n) (x : Lˣ) :
    pointLabel L φ d n (scalarLabelDomain φ a hc d n lam) (a.symm x) =
      pointLabel L φ d n lam x := by
  by_cases hx : x ∈ fixedTorus φ d
  · change pointLabel L φ d n (scalarLabelDomain φ a hc d n lam)
      (((torusEquiv φ a hc d).symm ⟨x,hx⟩).val) =
      pointLabel L φ d n lam (⟨x,hx⟩ : fixedTorus φ d).val
    rw [pointLabel_apply, pointLabel_apply, points_domain]
  · have hay : a.symm x ∉ fixedTorus φ d := by
      intro hy
      have hh := (torusEquiv φ a hc d ⟨a.symm x,hy⟩).property
      exact hx (by simpa only [torusEquiv_val, MulEquiv.apply_symm_apply] using hh)
    rw [pointLabel_outside _ _ _ _ _ _ hay, pointLabel_outside _ _ _ _ _ _ hx]

theorem marking_domain (lam : ScalarLabels L φ d n) (Λ μ : YoungDiagram) (x : Lˣ) :
    MarkedPointPartitionLabelsR6.outside
      (pointLabel L φ d n (scalarLabelDomain φ a hc d n lam)) Λ (a.symm x) =
        MarkedPointPartitionLabelsR6.outside (pointLabel L φ d n lam) Λ x ∧
    MarkedPointPartitionLabelsR6.middle
      (pointLabel L φ d n (scalarLabelDomain φ a hc d n lam)) Λ μ (a.symm x) =
        MarkedPointPartitionLabelsR6.middle (pointLabel L φ d n lam) Λ μ x := by
  simp only [MarkedPointPartitionLabelsR6.outside, MarkedPointPartitionLabelsR6.middle,
    pointLabel_domain, and_self]

end Feit.SourceScalarDomainPointsR6
