import Feit.FiniteDualTwoAlphabetTensorR6
import Feit.SourceUnequalIdentityProjectionR6
import Feit.SourceUnequalActualAdamsR6

/-! The original unequal two-colour Fourier numerator is the literal formal
two-alphabet Newton tensor on its actual nonempty support. Both source
staircases and their actual orbit weights remain. The unitary global sign
is explicit; no coefficient, scalar value or factorization is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalTwoAlphabetTensorR6
open MvPolynomial FiniteNewtonDeterminantR3 TwoAlphabetNewtonTensorR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open BoundedPermutationOrbitsR3 FiniteTorusCommonLevelSchurR4
open FiniteDualScalarExpressionsR6 TorusFourierSupportProjectionR6
open FiniteDualOrbitPowersR3
open MultialphabetSupportProjectionR6 FiniteDualSupportAdamsR6
open FiniteDualTwoAlphabetTensorR6

section Generic
variable (L : Type*) [Field L] [IsAlgClosed L] (φ : MulAut Lˣ)
  (Q : ℤ) (hφ : ∀ x, φ x=x^Q)
  (hQ : ∀ d : ℕ, 0<d → Q^d≠1 ∧ Q^d≠ -1)
  (m : ℕ) (hm : 0<m) (n : ℕ)
  [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1≤n)
  (hfinite : ∀ r : ℕ, 0<r → Finite (fixedTorus φ r))
  [Finite (fixedTorus φ m)]

theorem projected_product_labels (c : fixedTorus φ 1) (hc : c≠1)
    (label : Labels φ m ℂ n)
    (hself : ∀ o : Support φ m n label, (label.val o.val).transpose=label.val o.val) :
    keepVariables ℂ n (fixedPair φ n hn c)
      (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose label) =
      signedSubstitution L φ n hn c
        (formalProduct ℂ n (supportDegree φ m n label)
          (fun o => orbitWeight L φ Q hφ hQ m hm n c o.val)
          (fun o => label.val o.val)) := by
  rw [SourceUnequalIdentityProjectionR6.product_support_labels L φ Q hφ hQ m hm hfinite n label,
    map_prod, formalProduct, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  rw [hself o]
  change (keepVariables ℂ n (fixedPair φ n hn c)).restrictScalars ℚ
    (diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o.val)
      (label.val o.val)) =
    (signedSubstitution L φ n hn c).restrictScalars ℚ
      (diagramExpression (fun r => formalAtom ℂ n (supportDegree φ m n label o*r)
        (orbitWeight L φ Q hφ hQ m hm n c o.val ^ r)) (label.val o.val))
  rw [map_diagramExpression, map_diagramExpression]
  apply congrArg (fun P => diagramExpression P (label.val o.val))
  funext r
  change keepVariables ℂ n (fixedPair φ n hn c)
    (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o.val r) =
    signedSubstitution L φ n hn c
      (formalAtom ℂ n (degree φ m ℂ n o.val*r)
        (orbitWeight L φ Q hφ hQ m hm n c o.val ^ r))
  rw [signedSubstitution_atom, keep_power_fixedPair L φ Q hφ hQ m hm hfinite n hn c hc]
end Generic

section Source
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2
open FiniteDualSchurPolynomialsR3 SourceUnequalActualAdamsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b)

theorem linear_numerator (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) (hc : c≠1) :
    let n := rank k a b
    let label := linearLabel F L p ψ k h2kp lam a b ha hbpos hstable
    keepVariables ℂ n (fixedPair (scalarFrobenius F L) n (rank_pos ha hbpos) c)
      (linearExpression F L n label) =
      signedSubstitution L (scalarFrobenius F L) n (rank_pos ha hbpos) c
        (formalProduct ℂ n (supportDegree (scalarFrobenius F L) (commonLevel n) n label)
          (fun o => orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
            (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
            (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)
          (fun o => label.val o.val)) := by
  exact projected_product_labels L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel (rank k a b)) (commonLevel_pos _)
    (rank k a b) (rank_pos ha hbpos)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) c hc _
    (SourceUnequalDualSupportR6.support_selfTranspose F L p ψ (scalarFrobenius F L)
      (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
      k h2kp lam hstable a b ha hbpos)

theorem unitary_numerator (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) (hc : c≠1) :
    let n := rank k a b
    let label := unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable
    keepVariables ℂ n (fixedPair (inverseFrobenius F L) n (rank_pos ha hbpos) c)
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label) =
      (-1:ℂ)^(n/2+(k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)+
        k*FiniteGreenAlphabetR3.partitionStatistic (staircase b))) •
        signedSubstitution L (inverseFrobenius F L) n (rank_pos ha hbpos) c
          (formalProduct ℂ n (supportDegree (inverseFrobenius F L) (commonLevel n) n label)
            (fun o => orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
              (unitary_apply F L) (unitary_power_conditions F)
              (commonLevel n) (commonLevel_pos n) n c o.val)
            (fun o => label.val o.val)) := by
  dsimp only [SourceUnequalActualAdamsR6.unitaryLabel]
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul,
    SourceUnequalIdentityProjectionR6.unitary_signExponent F L p ψ k h2kp lam a b ha hbpos hstable]
  congr 1
  exact projected_product_labels L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel (rank k a b)) (commonLevel_pos _) (rank k a b) (rank_pos ha hbpos)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) c hc _
    (SourceUnequalDualSupportR6.support_selfTranspose F L p ψ (inverseFrobenius F L)
      (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
      k h2kp lam hstable a b ha hbpos)
end Source
end Feit.SourceUnequalTwoAlphabetTensorR6
