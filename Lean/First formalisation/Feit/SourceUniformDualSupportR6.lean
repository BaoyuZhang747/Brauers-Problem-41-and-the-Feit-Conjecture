import Feit.FiniteDualSupportAdamsR6
import Feit.OrdinaryUniformActualLabelsR6

/-! The exact manuscript uniform labels discharge the shape and degree-sum
premises of the full Fourier allocation expansion. The scalar/dual orbit
equivalence uses the original fixed psi in both split and unitary cases. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformDualSupportR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 ActualSourceScalarLabelsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open FiniteTorusDualLabelsR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

theorem linear_dual_shape (hstable : Stable (scalarFrobenius F L) k lam)
    (o : LinearDualOrbits F L (rank k a)) :
    (linearDualLabel F L p ψ k hkp lam a ha hstable).val o ≠ ⊥ →
      (linearDualLabel F L p ψ k hkp lam a ha hstable).val o = staircase a := by
  obtain ⟨u,rfl⟩ := (linearOrbitEquiv F L p ψ (rank k a)).surjective o
  change (linearLabelsEquiv F L p ψ (rank k a) _).val _ ≠ ⊥ →
    (linearLabelsEquiv F L p ψ (rank k a) _).val _ = staircase a
  rw [linearLabelsEquiv_apply]
  change orbitLabel (scalarFrobenius F L) k lam hstable a (rank k a).factorial u.val ≠ ⊥ →
    orbitLabel (scalarFrobenius F L) k lam hstable a (rank k a).factorial u.val = staircase a
  rw [orbitLabel_out]
  split_ifs
  · exact fun _ => rfl
  · exact fun h => False.elim (h rfl)

theorem unitary_dual_shape (hstable : Stable (inverseFrobenius F L) k lam)
    (o : UnitaryDualOrbits F L (rank k a)) :
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable).val o ≠ ⊥ →
      (unitaryDualLabel F L p ψ k hkp lam a ha hstable).val o = staircase a := by
  obtain ⟨u,rfl⟩ := (unitaryOrbitEquiv F L p ψ (rank k a)).surjective o
  change (unitaryLabelsEquiv F L p ψ (rank k a) _).val _ ≠ ⊥ →
    (unitaryLabelsEquiv F L p ψ (rank k a) _).val _ = staircase a
  rw [unitaryLabelsEquiv_apply]
  change orbitLabel (inverseFrobenius F L) k lam hstable a (rank k a).factorial u.val ≠ ⊥ →
    orbitLabel (inverseFrobenius F L) k lam hstable a (rank k a).factorial u.val = staircase a
  rw [orbitLabel_out]
  split_ifs
  · exact fun _ => rfl
  · exact fun h => False.elim (h rfl)

theorem linear_support_degree (hstable : Stable (scalarFrobenius F L) k lam) :
    (∑ o : Support (scalarFrobenius F L) (rank k a).factorial (rank k a)
      (linearDualLabel F L p ψ k hkp lam a ha hstable),
      supportDegree (scalarFrobenius F L) (rank k a).factorial (rank k a)
        (linearDualLabel F L p ψ k hkp lam a ha hstable) o) = k :=
  supportDegree_sum _ _ _ _ a k
    (linear_dual_shape F L p ψ k hkp lam a ha hstable) (staircase_card_pos ha) rfl

theorem unitary_support_degree (hstable : Stable (inverseFrobenius F L) k lam) :
    (∑ o : Support (inverseFrobenius F L) (rank k a).factorial (rank k a)
      (unitaryDualLabel F L p ψ k hkp lam a ha hstable),
      supportDegree (inverseFrobenius F L) (rank k a).factorial (rank k a)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable) o) = k :=
  supportDegree_sum _ _ _ _ a k
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable) (staircase_card_pos ha) rfl

end Feit.SourceUniformDualSupportR6
