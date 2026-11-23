import Feit.SourceUniformIdentityProjectionR6
import Feit.SourceUnequalDualSupportR6
import Feit.SourcePacketTwoColourR6

/-! The actual unequal same-psi full-dual numerator restricted to the
identity scalar alphabet. The original nested two-colour source label is
retained, including its small-coset priority on the overlap. The support
factorization and signed unitary exponent are proved from the actual label;
no factorization, theta-average or total multiplicity-one premise is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalIdentityProjectionR6
open MvPolynomial MultialphabetSupportProjectionR6 FiniteNewtonDeterminantR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 BoundedPermutationOrbitsR3
open FiniteDualOrbitPowersR3 FiniteTorusCommonLevelSchurR4 FiniteDualSupportAdamsR6
open FiniteDualAdamsOneBoxR6 TorusFourierSupportProjectionR6
open SourceUniformIdentityProjectionR6

section Generic
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x=x^Q)
  (hQ : ∀ d : ℕ, 0<d → Q^d≠1 ∧ Q^d≠ -1)
  (m : ℕ) (hm : 0<m) (hfinite : ∀ r : ℕ, 0<r → Finite (fixedTorus φ r))
  (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1≤n)
  [Finite (fixedTorus φ m)]

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem product_support_labels (label : Labels φ m ℂ n) :
    product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose label =
      ∏ o : Support φ m n label,
        diagramExpression (power L φ Q hφ hQ m hm hfinite n o.val) (label.val o.val).transpose := by
  symm
  apply Fintype.prod_of_injective (fun o : Support φ m n label => o.val) Subtype.val_injective
  · intro o ho
    have hz : label.val o=⊥ := by
      by_contra h
      exact ho ⟨⟨o,h⟩,rfl⟩
    change diagramExpression _ (label.val o).transpose = 1
    rw [hz]
    apply DualSchurCoefficientFieldR4.diagramExpression_of_card_zero
    exact (PartitionShapeEquivalenceR3.card_transpose ⊥).trans rfl
  · intro o
    rfl

theorem keep_product_labels_identity (label : Labels φ m ℂ n) :
    keepVariables ℂ n {fixedAlphabet φ n hn 1}
      (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose label) =
      ∏ o : Support φ m n label,
        diagramExpression (remainingPower L φ m n hn o.val) (label.val o.val).transpose := by
  rw [product_support_labels L φ Q hφ hQ m hm hfinite n label, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  apply keep_schur_identity L φ Q hφ hQ m hm hfinite n hn o.val
  rw [PartitionShapeEquivalenceR3.card_transpose]
  exact support_capacity L φ m n label o

omit [IsAlgClosed L] in
theorem rename_label_product (label : Labels φ m ℂ n)
    (μ : Support φ m n label → YoungDiagram) :
    rename (fun i : Fin n => (fixedAlphabet φ n hn 1,i))
      (∏ o : Support φ m n label,
        diagramExpression
          (fun j => (-1:ℂ)^(supportDegree φ m n label o*j-1) •
            psum (Fin n) ℂ (supportDegree φ m n label o*j)) (μ o)) =
      ∏ o : Support φ m n label,
        diagramExpression (remainingPower L φ m n hn o.val) (μ o) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  change ((rename (fun i : Fin n => (fixedAlphabet φ n hn 1,i))).restrictScalars ℚ)
    (diagramExpression _ _) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact rename_remainingPower L φ m n hn o.val j

end Generic

section Source
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2
open FiniteDualSchurPolynomialsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hb : 0<b)

private theorem statistic_bot : FiniteGreenAlphabetR3.partitionStatistic ⊥=0 := by
  unfold FiniteGreenAlphabetR3.partitionStatistic
  apply Finset.sum_eq_zero
  intro i _
  exact False.elim (YoungDiagram.notMem_bot (i.val,0)
    (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))

theorem unitary_signExponent (hstable : Stable (inverseFrobenius F L) k lam) :
    unitarySignExponent F L (rank k a b)
      (unitaryLabelsEquiv F L p ψ (rank k a b)
        (SourcePacketTwoColourR6.unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) =
      rank k a b/2 +
        (k*FiniteGreenAlphabetR3.partitionStatistic (staircase a) +
         k*FiniteGreenAlphabetR3.partitionStatistic (staircase b)) := by
  have hs := SourceUnequalDualSupportR6.dual_value_sum F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam hstable a b ha hb
    (fun μ => FiniteGreenAlphabetR3.partitionStatistic μ.transpose) (by
      have ht : (⊥:YoungDiagram).transpose=⊥ := by ext x; simp
      rw [ht,statistic_bot])
  simp only [staircase_transpose] at hs
  exact congrArg (fun t => rank k a b/2+t) hs

variable [IsAlgClosed L]

theorem linear_identity_projection (hstable : Stable (scalarFrobenius F L) k lam) :
    let n := rank k a b
    let label := linearLabelsEquiv F L p ψ n
      (SourcePacketTwoColourR6.linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)
    keepVariables ℂ n {fixedAlphabet (scalarFrobenius F L) n (rank_pos ha hb) 1}
      (linearExpression F L n label) =
      ∏ o : Support (scalarFrobenius F L) (commonLevel n) n label,
        diagramExpression
          (remainingPower L (scalarFrobenius F L) (commonLevel n) n (rank_pos ha hb) o.val)
          (label.val o.val) := by
  dsimp only
  refine (keep_product_labels_identity L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel (rank k a b)) (commonLevel_pos _)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (rank k a b) (rank_pos ha hb) _).trans ?_
  apply Finset.prod_congr rfl
  intro o _
  exact congrArg (diagramExpression
    (remainingPower L (scalarFrobenius F L) (commonLevel (rank k a b))
      (rank k a b) (rank_pos ha hb) o.val))
    (SourceUnequalDualSupportR6.support_selfTranspose F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam hstable a b ha hb o)

theorem unitary_identity_projection (hstable : Stable (inverseFrobenius F L) k lam) :
    let n := rank k a b
    let label := unitaryLabelsEquiv F L p ψ n
      (SourcePacketTwoColourR6.unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)
    keepVariables ℂ n {fixedAlphabet (inverseFrobenius F L) n (rank_pos ha hb) 1}
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label) =
      (-1:ℂ)^(n/2+(k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)+
        k*FiniteGreenAlphabetR3.partitionStatistic (staircase b))) •
      ∏ o : Support (inverseFrobenius F L) (commonLevel n) n label,
        diagramExpression
          (remainingPower L (inverseFrobenius F L) (commonLevel n) n (rank_pos ha hb) o.val)
          (label.val o.val) := by
  dsimp only
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul,
    unitary_signExponent F L p ψ k h2kp lam a b ha hb hstable]
  congr 1
  refine (keep_product_labels_identity L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel (rank k a b)) (commonLevel_pos _)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (rank k a b) (rank_pos ha hb) _).trans ?_
  apply Finset.prod_congr rfl
  intro o _
  exact congrArg (diagramExpression
    (remainingPower L (inverseFrobenius F L) (commonLevel (rank k a b))
      (rank k a b) (rank_pos ha hb) o.val))
    (SourceUnequalDualSupportR6.support_selfTranspose F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam hstable a b ha hb o)

end Source
end Feit.SourceUnequalIdentityProjectionR6
