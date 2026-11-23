import Feit.MarkedScalarLabelActionsR6

/-! Return reconstruction using the original lower labels at their fixed
ranks. Literal torus point functions avoid any dependent cast of the ranks
of transformed upper labels. Both actions and all marking comparisons are
derived from the same fixed source pairing. -/

noncomputable section
namespace Feit.MarkedScalarFixedRankReturnsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open MarkedScalarLabelsR6 MarkedScalarLabelActionsR6

theorem torusLabel_injective (L : Type*) [Field L] (phi : MulAut Lˣ)
    (d n : ℕ) [Finite (fixedTorus phi d)] :
    Function.Injective (torusLabel L phi d n) := by
  intro a b he
  apply Subtype.ext
  funext o
  have hv := congrFun he o.val.out
  change FinitePointPartitionLabelsR6.extend _ a (Quotient.mk _ o.val.out) =
    FinitePointPartitionLabelsR6.extend _ b (Quotient.mk _ o.val.out) at hv
  simpa only [Quotient.out_eq, FinitePointPartitionLabelsR6.extend_apply] using hv

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (Q : ℤ) (hphi : ∀ x, phi x = x ^ Q) (hQ : (Q : L) = 0)
  (d : ℕ) (hd : 0 < d) [Finite (fixedTorus phi d)]
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : ScalarLabels L phi d n)

theorem outside_power_points (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    torusLabel L phi d _
      (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd _ sigma
        (outsideLabels L phi d n Lambda lam)) =
      MarkedPointPartitionLabelsR6.outside
        (torusLabel L phi d n
          (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam)) Lambda := by
  funext y
  obtain ⟨x, rfl⟩ := (SourceScalarCyclotomicLabelsR6.scalarPowerPermutation
    F L p psi phi Q hphi hQ d hd sigma).surjective y
  change torusLabel L phi d _ _
    (SourceScalarCyclotomicLabelsR6.scalarPower F L p psi phi Q hphi hQ d hd sigma x) = _
  rw [point_power]
  change FinitePointPartitionLabelsR6.points _ (outsideLabels L phi d n Lambda lam) x = _
  rw [outside_points]
  exact (marking_power F L p psi phi Q hphi hQ d hd n Lambda ⊥ sigma lam x).1.symm

theorem middle_power_points (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    torusLabel L phi d _
      (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd _ sigma
        (middleLabels L phi d n Lambda mu lam)) =
      MarkedPointPartitionLabelsR6.middle
        (torusLabel L phi d n
          (SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam)) Lambda mu := by
  funext y
  obtain ⟨x, rfl⟩ := (SourceScalarCyclotomicLabelsR6.scalarPowerPermutation
    F L p psi phi Q hphi hQ d hd sigma).surjective y
  change torusLabel L phi d _ _
    (SourceScalarCyclotomicLabelsR6.scalarPower F L p psi phi Q hphi hQ d hd sigma x) = _
  rw [point_power]
  change FinitePointPartitionLabelsR6.points _ (middleLabels L phi d n Lambda mu lam) x = _
  rw [middle_points]
  exact (marking_power F L p psi phi Q hphi hQ d hd n Lambda mu sigma lam x).2.symm

theorem outside_scalar_points (c : fixedTorus phi 1) :
    torusLabel L phi d _
      (SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (outsideLabels L phi d n Lambda lam)) =
      MarkedPointPartitionLabelsR6.outside
        (torusLabel L phi d n
          (SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)) Lambda := by
  funext y
  obtain ⟨x, rfl⟩ := (Equiv.mulLeft (DivisorTorusPairingR4.inclusion phi 1 d (one_dvd d) c)).surjective y
  change torusLabel L phi d _ _ (DivisorTorusPairingR4.inclusion phi 1 d (one_dvd d) c * x) = _
  rw [point_scalar]
  change FinitePointPartitionLabelsR6.points _ (outsideLabels L phi d n Lambda lam) x = _
  rw [outside_points]
  exact (marking_scalar F L p psi phi Q hphi hQ d hd n Lambda ⊥ c lam x).1.symm

theorem middle_scalar_points (c : fixedTorus phi 1) :
    torusLabel L phi d _
      (SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (middleLabels L phi d n Lambda mu lam)) =
      MarkedPointPartitionLabelsR6.middle
        (torusLabel L phi d n
          (SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)) Lambda mu := by
  funext y
  obtain ⟨x, rfl⟩ := (Equiv.mulLeft (DivisorTorusPairingR4.inclusion phi 1 d (one_dvd d) c)).surjective y
  change torusLabel L phi d _ _ (DivisorTorusPairingR4.inclusion phi 1 d (one_dvd d) c * x) = _
  rw [point_scalar]
  change FinitePointPartitionLabelsR6.points _ (middleLabels L phi d n Lambda mu lam) x = _
  rw [middle_points]
  exact (marking_scalar F L p psi phi Q hphi hQ d hd n Lambda mu c lam x).2.symm

theorem power_eq_scalar_iff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (c : fixedTorus phi 1) :
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd n sigma lam =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam ↔
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd _ sigma
        (outsideLabels L phi d n Lambda lam) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (outsideLabels L phi d n Lambda lam) ∧
    SourceScalarCyclotomicLabelsR6.scalarLabelPower F L p psi phi Q hphi hQ d hd _ sigma
        (middleLabels L phi d n Lambda mu lam) =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (middleLabels L phi d n Lambda mu lam) := by
  rw [← (torusLabel_injective L phi d n).eq_iff,
    MarkedPointPartitionLabelsR6.reconstruction_iff _ Lambda mu]
  rw [← outside_power_points F L p psi phi Q hphi hQ d hd n Lambda lam sigma,
    ← outside_scalar_points F L p psi phi Q hphi hQ d hd n Lambda lam c,
    ← middle_power_points F L p psi phi Q hphi hQ d hd n Lambda mu lam sigma,
    ← middle_scalar_points F L p psi phi Q hphi hQ d hd n Lambda mu lam c]
  rw [(torusLabel_injective L phi d _).eq_iff,
    (torusLabel_injective L phi d _).eq_iff]

theorem scalar_eq_self_iff (c : fixedTorus phi 1) :
    SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam = lam ↔
    SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (outsideLabels L phi d n Lambda lam) = outsideLabels L phi d n Lambda lam ∧
    SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd _ c
        (middleLabels L phi d n Lambda mu lam) = middleLabels L phi d n Lambda mu lam := by
  rw [← (torusLabel_injective L phi d n).eq_iff,
    MarkedPointPartitionLabelsR6.reconstruction_iff _ Lambda mu]
  rw [← outside_scalar_points F L p psi phi Q hphi hQ d hd n Lambda lam c,
    ← middle_scalar_points F L p psi phi Q hphi hQ d hd n Lambda mu lam c]
  rw [← outside_points L phi d n Lambda lam, ← middle_points L phi d n Lambda mu lam]
  change (_ = torusLabel L phi d _ (outsideLabels L phi d n Lambda lam) ∧
    _ = torusLabel L phi d _ (middleLabels L phi d n Lambda mu lam)) ↔ _
  rw [(torusLabel_injective L phi d _).eq_iff,
    (torusLabel_injective L phi d _).eq_iff]

end Feit.MarkedScalarFixedRankReturnsR6
