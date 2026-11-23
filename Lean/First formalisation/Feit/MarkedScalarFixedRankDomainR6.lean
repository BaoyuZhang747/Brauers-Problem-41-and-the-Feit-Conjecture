import Feit.MarkedScalarFixedRankReturnsR6
import Feit.SourceScalarDomainPointsR6

/-! Actual domain action versus scalar multiplication is reconstructed from
the same original marked lower labels at their fixed ranks. No comparison of
characters or dependent rank transport is supplied. -/

noncomputable section
namespace Feit.MarkedScalarFixedRankDomainR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open MarkedScalarLabelsR6 MarkedScalarFixedRankReturnsR6
open SourceScalarDomainLabelsR6 SourceScalarDomainPointsR6 FiniteTorusDomainActionR6

variable (L : Type*) [Field L] (phi a : MulAut Lˣ) (hc : Commute phi a)
  (d n : ℕ) [Finite (fixedTorus phi d)]
  (Lambda mu : YoungDiagram) (lam : ScalarLabels L phi d n)

theorem outside_domain_points :
    torusLabel L phi d _ (scalarLabelDomain phi a hc d _ (outsideLabels L phi d n Lambda lam)) =
      MarkedPointPartitionLabelsR6.outside
        (torusLabel L phi d n (scalarLabelDomain phi a hc d n lam)) Lambda := by
  funext y
  obtain ⟨x,rfl⟩ := (torusEquiv phi a hc d).symm.surjective y
  change FinitePointPartitionLabelsR6.points _ _ ((torusEquiv phi a hc d).symm x) = _
  rw [points_domain]
  change torusLabel L phi d _ (outsideLabels L phi d n Lambda lam) x = _
  simp only [torusLabel, outside_points]
  simp only [MarkedPointPartitionLabelsR6.outside,torusLabel,points_domain]
  rw [points_domain L phi a hc d n lam x]

theorem middle_domain_points :
    torusLabel L phi d _ (scalarLabelDomain phi a hc d _ (middleLabels L phi d n Lambda mu lam)) =
      MarkedPointPartitionLabelsR6.middle
        (torusLabel L phi d n (scalarLabelDomain phi a hc d n lam)) Lambda mu := by
  funext y
  obtain ⟨x,rfl⟩ := (torusEquiv phi a hc d).symm.surjective y
  change FinitePointPartitionLabelsR6.points _ _ ((torusEquiv phi a hc d).symm x) = _
  rw [points_domain]
  change torusLabel L phi d _ (middleLabels L phi d n Lambda mu lam) x = _
  simp only [torusLabel, middle_points]
  simp only [MarkedPointPartitionLabelsR6.middle,torusLabel,points_domain]
  rw [points_domain L phi a hc d n lam x]

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hphi : ∀x,phi x=x^Q) (hQ : (Q:L)=0) (hd : 0<d)

theorem domain_eq_scalar_iff (c : fixedTorus phi 1) :
    scalarLabelDomain phi a hc d n lam =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam ↔
    scalarLabelDomain phi a hc d _ (outsideLabels L phi d n Lambda lam) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (outsideLabels L phi d n Lambda lam) ∧
    scalarLabelDomain phi a hc d _ (middleLabels L phi d n Lambda mu lam) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (middleLabels L phi d n Lambda mu lam) := by
  rw [← (torusLabel_injective L phi d n).eq_iff,MarkedPointPartitionLabelsR6.reconstruction_iff _ Lambda mu]
  rw [← outside_domain_points L phi a hc d n Lambda lam,
    ← middle_domain_points L phi a hc d n Lambda mu lam,
    ← outside_scalar_points F L p psi phi Q hphi hQ d hd n Lambda lam c,
    ← middle_scalar_points F L p psi phi Q hphi hQ d hd n Lambda mu lam c]
  rw [(torusLabel_injective L phi d _).eq_iff,(torusLabel_injective L phi d _).eq_iff]

theorem domain_domain_eq_scalar_iff (b : MulAut Lˣ) (hb : Commute phi b)
    (c : fixedTorus phi 1) :
    scalarLabelDomain phi a hc d n (scalarLabelDomain phi b hb d n lam) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam ↔
    scalarLabelDomain phi a hc d _ (scalarLabelDomain phi b hb d _ (outsideLabels L phi d n Lambda lam)) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (outsideLabels L phi d n Lambda lam) ∧
    scalarLabelDomain phi a hc d _ (scalarLabelDomain phi b hb d _ (middleLabels L phi d n Lambda mu lam)) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (middleLabels L phi d n Lambda mu lam) := by
  rw [← (torusLabel_injective L phi d n).eq_iff,MarkedPointPartitionLabelsR6.reconstruction_iff _ Lambda mu]
  have hout : torusLabel L phi d _
      (scalarLabelDomain phi a hc d _ (scalarLabelDomain phi b hb d _ (outsideLabels L phi d n Lambda lam))) =
      MarkedPointPartitionLabelsR6.outside (torusLabel L phi d n
        (scalarLabelDomain phi a hc d n (scalarLabelDomain phi b hb d n lam))) Lambda := by
    classical
    funext y
    obtain ⟨x,rfl⟩ := (torusEquiv phi a hc d).symm.surjective y
    change FinitePointPartitionLabelsR6.points _ _ ((torusEquiv phi a hc d).symm x) = _
    rw [points_domain]
    exact (congrFun (outside_domain_points L phi b hb d n Lambda lam) x).trans
      (congrArg (fun D : YoungDiagram => if D=Lambda then MarkedPointPartitionLabelsR6.oneBox else ⊥)
        (points_domain L phi a hc d n (scalarLabelDomain phi b hb d n lam) x).symm)
  have hmid : torusLabel L phi d _
      (scalarLabelDomain phi a hc d _ (scalarLabelDomain phi b hb d _ (middleLabels L phi d n Lambda mu lam))) =
      MarkedPointPartitionLabelsR6.middle (torusLabel L phi d n
        (scalarLabelDomain phi a hc d n (scalarLabelDomain phi b hb d n lam))) Lambda mu := by
    classical
    funext y
    obtain ⟨x,rfl⟩ := (torusEquiv phi a hc d).symm.surjective y
    change FinitePointPartitionLabelsR6.points _ _ ((torusEquiv phi a hc d).symm x) = _
    rw [points_domain]
    exact (congrFun (middle_domain_points L phi b hb d n Lambda mu lam) x).trans
      (congrArg (fun D : YoungDiagram => if D=Lambda then mu else D)
        (points_domain L phi a hc d n (scalarLabelDomain phi b hb d n lam) x).symm)
  rw [← hout,← hmid,
    ← outside_scalar_points F L p psi phi Q hphi hQ d hd n Lambda lam c,
    ← middle_scalar_points F L p psi phi Q hphi hQ d hd n Lambda mu lam c]
  rw [(torusLabel_injective L phi d _).eq_iff,(torusLabel_injective L phi d _).eq_iff]

end Feit.MarkedScalarFixedRankDomainR6
