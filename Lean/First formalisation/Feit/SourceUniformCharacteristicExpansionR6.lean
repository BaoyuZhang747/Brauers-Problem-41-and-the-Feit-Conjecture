import Feit.SourceUniformDualSupportR6

/-! The canonical full-dual characteristic polynomial for the actual uniform
source label, after the literal two-alphabet projection and one-letter
specialization, is the proved allocation polynomial.  The same original psi,
lambda coset and actual minimal-orbit weights are retained.  The unitary
global sign is computed from the actual support degree sum; it is not dropped
or supplied as a premise.  This is a polynomial identity, not an equality
with a theta/eta functional or an evaluated character coefficient. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformCharacteristicExpansionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelSchurR4 FiniteDualSupportAdamsR6
open FiniteDualSchurPolynomialsR3 FiniteDualOrbitPowersR3
open FiniteDualAdamsOneBoxR6 FiniteDualScalarExpressionsR6
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open StaircaseAdamsProductR6 StaircaseYoungDiagramsR2
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteScalarFrobeniusOrbitsR3
open FiniteFrobeniusPowerTransformR3 OrdinaryUniformRootCosetR6
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6 SourceUniformDualSupportR6

section GenericSign
variable {L : Type*} [Field L] (φ : MulAut Lˣ) (m n : ℕ)
  [Finite (fixedTorus φ m)]

theorem signExponent_uniform (label : Labels φ m ℂ n) (a k : ℕ)
    (hshape : ∀ o, label.val o ≠ ⊥ → label.val o = staircase a)
    (hdegree : (∑ o : Support φ m n label, supportDegree φ m n label o) = k) :
    signExponent L φ m n YoungDiagram.transpose label =
      n / 2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a) := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
  have hstat : FiniteGreenAlphabetR3.partitionStatistic ⊥ = 0 := by
    unfold FiniteGreenAlphabetR3.partitionStatistic
    apply Finset.sum_eq_zero
    intro i _
    exact False.elim (YoungDiagram.notMem_bot (i.val, 0)
      (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
  have hs : (∑ o : Support φ m n label, supportDegree φ m n label o *
      FiniteGreenAlphabetR3.partitionStatistic (staircase a)) =
      ∑ o : BoundedDualOrbits φ m ℂ n, degree φ m ℂ n o *
        FiniteGreenAlphabetR3.partitionStatistic (label.val o).transpose := by
    apply Fintype.sum_of_injective (fun o : Support φ m n label => o.val)
      Subtype.val_injective
    · intro o ho
      have hz : label.val o = ⊥ := by
        by_contra hn
        exact ho ⟨⟨o, hn⟩, rfl⟩
      rw [hz, hbot, hstat, mul_zero]
    · intro o
      rw [hshape o.val o.property, staircase_transpose]
      rfl
  unfold signExponent
  rw [← hs, ← Finset.sum_mul, hdegree]

end GenericSign

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

theorem unitary_signExponent (hstable : Stable (inverseFrobenius F L) k lam) :
    unitarySignExponent F L (rank k a)
      (unitaryDualLabel F L p ψ k hkp lam a ha hstable) =
      rank k a / 2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a) :=
  signExponent_uniform (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a)
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable) a k
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable)
    (unitary_support_degree F L p ψ k hkp lam a ha hstable)

variable [IsAlgClosed L]

theorem linear_expansion (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) (hc : c ≠ 1) (v : Fin (rank k a)) :
    let n := rank k a
    let label := linearDualLabel F L p ψ k hkp lam a ha hstable
    oneAlphabet ℂ n (fixedAlphabet (scalarFrobenius F L) n (rank_pos ha) c) v
      (keepVariables ℂ n (fixedPair (scalarFrobenius F L) n (rank_pos ha) c)
        (linearExpression F L n label)) =
      ∑ s : Support (scalarFrobenius F L) (commonLevel n) n label → Finset (Fin a),
        Polynomial.C (allocationWeight (supportDegree (scalarFrobenius F L) (commonLevel n) n label)
          (fun o => remainingPower L (scalarFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
          (fun o => MvPolynomial.C (orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
            (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
            (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)) s) *
        Polynomial.X ^ allocationDegree (supportDegree (scalarFrobenius F L) (commonLevel n) n label) s := by
  exact oneAlphabet_keep_product L (scalarFrobenius F L) (commonLevel (rank k a))
    (rank k a) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel_pos (rank k a))
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) (rank_pos ha) c hc v
    (linearDualLabel F L p ψ k hkp lam a ha hstable) a
    (linear_dual_shape F L p ψ k hkp lam a ha hstable)

theorem unitary_expansion (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) (hc : c ≠ 1) (v : Fin (rank k a)) :
    let n := rank k a
    let label := unitaryDualLabel F L p ψ k hkp lam a ha hstable
    oneAlphabet ℂ n (fixedAlphabet (inverseFrobenius F L) n (rank_pos ha) c) v
      (keepVariables ℂ n (fixedPair (inverseFrobenius F L) n (rank_pos ha) c)
        (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label)) =
      (-1 : ℂ) ^ (n / 2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
      ∑ s : Support (inverseFrobenius F L) (commonLevel n) n label → Finset (Fin a),
        Polynomial.C (allocationWeight (supportDegree (inverseFrobenius F L) (commonLevel n) n label)
          (fun o => remainingPower L (inverseFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
          (fun o => MvPolynomial.C (orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
            (unitary_apply F L) (unitary_power_conditions F)
            (commonLevel n) (commonLevel_pos n) n c o.val)) s) *
        Polynomial.X ^ allocationDegree (supportDegree (inverseFrobenius F L) (commonLevel n) n label) s := by
  dsimp only
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul, map_smul,
    unitary_signExponent F L p ψ k hkp lam a ha hstable]
  congr 1
  exact oneAlphabet_keep_product L (inverseFrobenius F L) (commonLevel (rank k a))
    (rank k a) (-(Nat.card F : ℤ)) (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel_pos (rank k a))
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) (rank_pos ha) c hc v
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable) a
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable)

theorem linear_expansion_coeff (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) (hc : c ≠ 1) (v : Fin (rank k a)) (e : ℕ) :
    let n := rank k a
    let label := linearDualLabel F L p ψ k hkp lam a ha hstable
    (oneAlphabet ℂ n (fixedAlphabet (scalarFrobenius F L) n (rank_pos ha) c) v
      (keepVariables ℂ n (fixedPair (scalarFrobenius F L) n (rank_pos ha) c)
        (linearExpression F L n label))).coeff e =
      ∑ s ∈ (Finset.univ.filter fun s :
          Support (scalarFrobenius F L) (commonLevel n) n label → Finset (Fin a) =>
            allocationDegree (supportDegree (scalarFrobenius F L) (commonLevel n) n label) s = e),
        allocationWeight (supportDegree (scalarFrobenius F L) (commonLevel n) n label)
          (fun o => remainingPower L (scalarFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
          (fun o => MvPolynomial.C (orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
            (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
            (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c o.val)) s := by
  exact oneAlphabet_keep_product_coeff L (scalarFrobenius F L) (commonLevel (rank k a))
    (rank k a) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel_pos (rank k a))
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) (rank_pos ha) c hc v
    (linearDualLabel F L p ψ k hkp lam a ha hstable) a e
    (linear_dual_shape F L p ψ k hkp lam a ha hstable)

theorem unitary_expansion_coeff (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) (hc : c ≠ 1) (v : Fin (rank k a)) (e : ℕ) :
    let n := rank k a
    let label := unitaryDualLabel F L p ψ k hkp lam a ha hstable
    (oneAlphabet ℂ n (fixedAlphabet (inverseFrobenius F L) n (rank_pos ha) c) v
      (keepVariables ℂ n (fixedPair (inverseFrobenius F L) n (rank_pos ha) c)
        (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label))).coeff e =
      (-1 : ℂ) ^ (n / 2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
      ∑ s ∈ (Finset.univ.filter fun s :
          Support (inverseFrobenius F L) (commonLevel n) n label → Finset (Fin a) =>
            allocationDegree (supportDegree (inverseFrobenius F L) (commonLevel n) n label) s = e),
        allocationWeight (supportDegree (inverseFrobenius F L) (commonLevel n) n label)
          (fun o => remainingPower L (inverseFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
          (fun o => MvPolynomial.C (orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
            (unitary_apply F L) (unitary_power_conditions F)
            (commonLevel n) (commonLevel_pos n) n c o.val)) s := by
  dsimp only
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul, map_smul,
    Polynomial.coeff_smul, unitary_signExponent F L p ψ k hkp lam a ha hstable]
  congr 1
  exact oneAlphabet_keep_product_coeff L (inverseFrobenius F L) (commonLevel (rank k a))
    (rank k a) (-(Nat.card F : ℤ)) (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel_pos (rank k a))
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) (rank_pos ha) c hc v
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable) a e
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable)

end Feit.SourceUniformCharacteristicExpansionR6
