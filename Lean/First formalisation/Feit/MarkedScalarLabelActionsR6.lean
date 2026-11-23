import Feit.MarkedScalarLabelsR6
import Feit.SourceScalarCyclotomicLabelsR6

/-! Marking and reconstruction commute with the actual same-psi scalar
action and cyclotomic-closure coefficient power action. The statements are
literal partition functions on the original finite torus; no Harish-Chandra
character, multiplicity or rational conjugation is assumed.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedScalarLabelActionsR6
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open YoungDiagramRemovableDominoR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (d : ℕ) (hd : 0<d) (n : ℕ) [Finite (fixedTorus φ d)]

theorem extend_scalar (c : fixedTorus φ 1) (lam : ScalarLabels L φ d n)
    (o : Orbits (torusAutomorphism φ d).toEquiv) :
    FinitePointPartitionLabelsR6.extend (torusAutomorphism φ d).toEquiv
      (SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam)
      (SourceScalarLabelActionR5.scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o)=
      FinitePointPartitionLabelsR6.extend (torusAutomorphism φ d).toEquiv lam o := by
  unfold FinitePointPartitionLabelsR6.extend
  have he := SourceScalarLabelActionR5.scalarOrbitAction_degree F L p ψ φ Q hφ hQ d hd c o
  by_cases ho : 0<orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o≤n
  · have ho' : 0<orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarLabelActionR5.scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) ∧
        orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarLabelActionR5.scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o)≤n := by simpa only [he] using ho
    simp only [dif_pos ho,dif_pos ho']
    exact SourceScalarLabelActionR5.scalarLabelAction_apply F L p ψ φ Q hφ hQ d hd n c lam ⟨o,ho⟩
  · have ho' : ¬(0<orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarLabelActionR5.scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o) ∧
        orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarLabelActionR5.scalarOrbitAction F L p ψ φ Q hφ hQ d hd c o)≤n) := by simpa only [he] using ho
    simp only [dif_neg ho,dif_neg ho']

theorem point_scalar (c : fixedTorus φ 1) (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    MarkedScalarLabelsR6.torusLabel L φ d n
      (SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam)
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c*x)=
      MarkedScalarLabelsR6.torusLabel L φ d n lam x :=
  extend_scalar F L p ψ φ Q hφ hQ d hd n c lam (Quotient.mk _ x)

theorem extend_power (σ : cyclotomicClosure≃ₐ[ℚ]cyclotomicClosure)
    (lam : ScalarLabels L φ d n) (o : Orbits (torusAutomorphism φ d).toEquiv) :
    FinitePointPartitionLabelsR6.extend (torusAutomorphism φ d).toEquiv
      (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam)
      (SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o)=
      FinitePointPartitionLabelsR6.extend (torusAutomorphism φ d).toEquiv lam o := by
  unfold FinitePointPartitionLabelsR6.extend
  have he := SourceScalarCyclotomicLabelsR6.scalarOrbitPower_degree F L p ψ φ Q hφ hQ d hd σ o
  by_cases ho : 0<orbitDegree (torusAutomorphism φ d).toEquiv o ∧
      orbitDegree (torusAutomorphism φ d).toEquiv o≤n
  · have ho' : 0<orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) ∧
        orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o)≤n := by simpa only [he] using ho
    simp only [dif_pos ho,dif_pos ho']
    exact SourceScalarCyclotomicLabelsR6.scalarLabelPower_apply F L p ψ φ Q hφ hQ d hd n σ lam ⟨o,ho⟩
  · have ho' : ¬(0<orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o) ∧
        orbitDegree (torusAutomorphism φ d).toEquiv
        (SourceScalarCyclotomicLabelsR6.scalarOrbitPower F L p ψ φ Q hφ hQ d hd σ o)≤n) := by simpa only [he] using ho
    simp only [dif_neg ho,dif_neg ho']

theorem point_power (σ : cyclotomicClosure≃ₐ[ℚ]cyclotomicClosure)
    (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    MarkedScalarLabelsR6.torusLabel L φ d n
      (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam)
      (SourceScalarCyclotomicLabelsR6.scalarPower F L p ψ φ Q hφ hQ d hd σ x)=
      MarkedScalarLabelsR6.torusLabel L φ d n lam x :=
  extend_power F L p ψ φ Q hφ hQ d hd n σ lam (Quotient.mk _ x)

variable (Λ μ : YoungDiagram)

theorem marking_scalar (c : fixedTorus φ 1) (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    MarkedPointPartitionLabelsR6.outside
      (MarkedScalarLabelsR6.torusLabel L φ d n
        (SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam)) Λ
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c*x)=
        MarkedPointPartitionLabelsR6.outside (MarkedScalarLabelsR6.torusLabel L φ d n lam) Λ x ∧
    MarkedPointPartitionLabelsR6.middle
      (MarkedScalarLabelsR6.torusLabel L φ d n
        (SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam)) Λ μ
      (DivisorTorusPairingR4.inclusion φ 1 d (one_dvd d) c*x)=
        MarkedPointPartitionLabelsR6.middle (MarkedScalarLabelsR6.torusLabel L φ d n lam) Λ μ x := by
  simp only [MarkedPointPartitionLabelsR6.outside,MarkedPointPartitionLabelsR6.middle,point_scalar,and_self]

theorem marking_power (σ : cyclotomicClosure≃ₐ[ℚ]cyclotomicClosure)
    (lam : ScalarLabels L φ d n) (x : fixedTorus φ d) :
    MarkedPointPartitionLabelsR6.outside
      (MarkedScalarLabelsR6.torusLabel L φ d n
        (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam)) Λ
      (SourceScalarCyclotomicLabelsR6.scalarPower F L p ψ φ Q hφ hQ d hd σ x)=
        MarkedPointPartitionLabelsR6.outside (MarkedScalarLabelsR6.torusLabel L φ d n lam) Λ x ∧
    MarkedPointPartitionLabelsR6.middle
      (MarkedScalarLabelsR6.torusLabel L φ d n
        (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam)) Λ μ
      (SourceScalarCyclotomicLabelsR6.scalarPower F L p ψ φ Q hφ hQ d hd σ x)=
        MarkedPointPartitionLabelsR6.middle (MarkedScalarLabelsR6.torusLabel L φ d n lam) Λ μ x := by
  simp only [MarkedPointPartitionLabelsR6.outside,MarkedPointPartitionLabelsR6.middle,point_power,and_self]

theorem power_eq_scalar_iff (hdom : RemovableDomino Λ μ)
    (σ : cyclotomicClosure≃ₐ[ℚ]cyclotomicClosure) (c : fixedTorus φ 1)
    (lam : ScalarLabels L φ d n) :
    let a := SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p ψ φ Q hφ hQ d hd n σ lam
    let b := SourceScalarLabelActionR5.scalarLabelAction F L p ψ φ Q hφ hQ d hd n c lam
    a=b ↔
      ScalarLabelPointExtensionR6.pointLabel L φ d _ (MarkedScalarLabelsR6.outsideLabels L φ d n Λ a)=
        ScalarLabelPointExtensionR6.pointLabel L φ d _ (MarkedScalarLabelsR6.outsideLabels L φ d n Λ b) ∧
      ScalarLabelPointExtensionR6.pointLabel L φ d _ (MarkedScalarLabelsR6.middleLabels L φ d n Λ μ a)=
        ScalarLabelPointExtensionR6.pointLabel L φ d _ (MarkedScalarLabelsR6.middleLabels L φ d n Λ μ b) :=
  MarkedScalarLabelsR6.reconstruction_iff L φ d n Λ μ _ hdom _

end Feit.MarkedScalarLabelActionsR6
