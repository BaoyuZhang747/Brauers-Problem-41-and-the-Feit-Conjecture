import Feit.FiniteDualTwoAlphabetTensorR6
import Feit.SourceUniformCharacteristicExpansionR6

/-! Exact unspecialized two-alphabet tensor numerators for the original
same-psi uniform labels.  Both alphabets retain all their variables; the
unitary global sign is explicit.  This is the source-polynomial join before
selection of the actual fiber degrees and before the theta functional. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformTwoAlphabetTensorR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelSchurR4 FiniteDualSupportAdamsR6
open FiniteDualSchurPolynomialsR3 FiniteDualScalarExpressionsR6
open FiniteDualOrbitPowersR3 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open FiniteScalarFrobeniusOrbitsR3 FiniteFrobeniusPowerTransformR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformActualLabelsR6
open OrdinaryUniformTorusLabelR6
open SourceUniformDualSupportR6 SourceUniformCharacteristicExpansionR6
open TwoAlphabetNewtonTensorR6 FiniteDualTwoAlphabetTensorR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

theorem linear_numerator (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) (hc : c ≠ 1) :
    let n := rank k a
    let label := linearDualLabel F L p ψ k hkp lam a ha hstable
    keepVariables ℂ n (fixedPair (scalarFrobenius F L) n (rank_pos ha) c)
      (linearExpression F L n label) =
      signedSubstitution L (scalarFrobenius F L) n (rank_pos ha) c
        (formalProduct ℂ n (supportDegree (scalarFrobenius F L) (commonLevel n) n label)
          (fun o => orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
            (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
            (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
          (fun _ => StaircaseYoungDiagramsR2.staircase a)) := by
  exact projected_product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel (rank k a)) (commonLevel_pos (rank k a))
    (rank k a) (rank_pos ha)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) c hc
    (linearDualLabel F L p ψ k hkp lam a ha hstable) a
    (linear_dual_shape F L p ψ k hkp lam a ha hstable)

theorem unitary_numerator (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) (hc : c ≠ 1) :
    let n := rank k a
    let label := unitaryDualLabel F L p ψ k hkp lam a ha hstable
    keepVariables ℂ n (fixedPair (inverseFrobenius F L) n (rank_pos ha) c)
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label) =
      (-1 : ℂ)^(n/2 + k*FiniteGreenAlphabetR3.partitionStatistic (StaircaseYoungDiagramsR2.staircase a)) •
        signedSubstitution L (inverseFrobenius F L) n (rank_pos ha) c
          (formalProduct ℂ n (supportDegree (inverseFrobenius F L) (commonLevel n) n label)
            (fun o => orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
              (unitary_apply F L) (unitary_power_conditions F)
              (commonLevel n) (commonLevel_pos n) n c o.val)
            (fun _ => StaircaseYoungDiagramsR2.staircase a)) := by
  dsimp only
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul,
    unitary_signExponent F L p ψ k hkp lam a ha hstable]
  apply congrArg (fun z => (-1 : ℂ)^((rank k a)/2 +
    k*FiniteGreenAlphabetR3.partitionStatistic (StaircaseYoungDiagramsR2.staircase a)) • z)
  exact projected_product L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel (rank k a)) (commonLevel_pos (rank k a)) (rank k a) (rank_pos ha)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) c hc
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable) a
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable)

end Feit.SourceUniformTwoAlphabetTensorR6
