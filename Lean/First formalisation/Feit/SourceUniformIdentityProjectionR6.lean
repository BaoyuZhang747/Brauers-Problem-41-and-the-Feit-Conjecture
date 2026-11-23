import Feit.SourceUniformCharacteristicExpansionR6

/-! Project the actual full-dual uniform numerator to the single identity
scalar alphabet. The literal torus fiber consists only of 1, so every
minimal character has value 1 there. The source support and its degree/card
capacity remain actual; the global unitary sign is retained. This is a
polynomial identity, not a theta-average or multiplicity-one premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformIdentityProjectionR6
open MvPolynomial MultialphabetSupportProjectionR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open TorusFourierSupportProjectionR6 FiniteDualAdamsOneBoxR6
open FiniteNewtonDeterminantR3 FiniteTorusDualLabelsR3
open FiniteDualOrbitPowersR3 FiniteTorusCommonLevelSchurR4 FiniteDualSupportAdamsR6

section Torus
variable {T : Type*} [CommGroup T] (φ : MulAut T)
  (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1≤n)
  {R : Type*} [CommRing R]

theorem keep_fourierPower_identity (r : ℕ) (hr : 0<r) (hrn : r≤n)
    [Fintype (fixedTorus φ r)] (ξ : fixedTorus φ r →* Rˣ) :
    keepVariables R n {fixedAlphabet φ n hn 1} (fourierPower φ n r hr hrn ξ) =
      (-1:R)^(r-1) • orbitPower φ n (fixedAlphabet φ n hn 1) r := by
  have h1 : scalarOrbit φ n r hr hrn 1 = fixedAlphabet φ n hn 1 :=
    (scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn 1 1).mpr (map_one _).symm
  rw [keep_fourierPower]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp only [h1, Finset.mem_singleton, if_true, degree_fixedAlphabet,
      Nat.div_one, map_one, Units.val_one, one_smul]
  · intro y _ hy
    have hne : scalarOrbit φ n r hr hrn y ≠ fixedAlphabet φ n hn 1 := by
      intro he
      apply hy
      simpa only [map_one] using (scalarOrbit_eq_fixedAlphabet φ n hn r hr hrn y 1).mp he
    simp only [Finset.mem_singleton, if_neg hne]
  · simp

end Torus

section Dual
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x=x^Q)
  (hQ : ∀ d : ℕ, 0<d → Q^d≠1 ∧ Q^d≠ -1)
  (m : ℕ) (hm : 0<m) (hfinite : ∀ r : ℕ, 0<r → Finite (fixedTorus φ r))
  (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1≤n)

theorem keep_power_identity (o : BoundedDualOrbits φ m ℂ n) (j : ℕ)
    (hj : 0<j) (hbound : degree φ m ℂ n o*j≤n) :
    keepVariables ℂ n {fixedAlphabet φ n hn 1}
      (power L φ Q hφ hQ m hm hfinite n o j) = remainingPower L φ m n hn o j := by
  unfold power
  split
  next h =>
    let : Finite (fixedTorus φ (degree φ m ℂ n o*j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ n o).1 h.1)
    let : Fintype (fixedTorus φ (degree φ m ℂ n o*j)) := Fintype.ofFinite _
    rw [keep_fourierPower_identity φ n hn]
    rfl
  next h => exact False.elim (h ⟨hj,hbound⟩)

theorem keep_schur_identity (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram)
    (hbound : degree φ m ℂ n o*μ.card≤n) :
    keepVariables ℂ n {fixedAlphabet φ n hn 1}
      (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ) =
        diagramExpression (remainingPower L φ m n hn o) μ := by
  change ((keepVariables ℂ n {fixedAlphabet φ n hn 1}).restrictScalars ℚ)
    (diagramExpression _ μ) = _
  rw [map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hcard
  exact keep_power_identity L φ Q hφ hQ m hm hfinite n hn o j hj
    ((Nat.mul_le_mul_left _ hcard).trans hbound)

variable [Finite (fixedTorus φ m)]

omit [IsAlgClosed L] in
theorem rename_remainingPower (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    rename (fun i : Fin n => (fixedAlphabet φ n hn 1,i))
      ((-1:ℂ)^(degree φ m ℂ n o*j-1) • psum (Fin n) ℂ (degree φ m ℂ n o*j)) =
        remainingPower L φ m n hn o j := by
  simp only [map_smul, remainingPower, psum, orbitPower, map_sum, map_pow, rename_X]

omit [IsAlgClosed L] in
theorem rename_identity_product (label : Labels φ m ℂ n) (a : ℕ) :
    rename (fun i : Fin n => (fixedAlphabet φ n hn 1,i))
      (∏ o : Support φ m n label,
        diagramExpression
          (fun j => (-1:ℂ)^(supportDegree φ m n label o*j-1) •
            psum (Fin n) ℂ (supportDegree φ m n label o*j))
          (StaircaseYoungDiagramsR2.staircase a)) =
      ∏ o : Support φ m n label,
        diagramExpression (remainingPower L φ m n hn o.val) (StaircaseYoungDiagramsR2.staircase a) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  change ((rename (fun i : Fin n => (fixedAlphabet φ n hn 1,i))).restrictScalars ℚ)
    (diagramExpression _ _) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact rename_remainingPower L φ m n hn o.val j

omit [IsAlgClosed L] [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem support_capacity (label : Labels φ m ℂ n) (o : Support φ m n label) :
    supportDegree φ m n label o * (label.val o.val).card ≤ n := by
  have hb := Finset.single_le_sum
    (f := fun q => degree φ m ℂ n q * (label.val q).card)
    (fun q _ => Nat.zero_le _) (Finset.mem_univ o.val)
  rw [label.property] at hb
  exact hb

theorem keep_product_identity (label : Labels φ m ℂ n) (a : ℕ)
    (hshape : ∀ o, label.val o ≠ ⊥ → label.val o=StaircaseYoungDiagramsR2.staircase a) :
    keepVariables ℂ n {fixedAlphabet φ n hn 1}
      (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose label) =
        ∏ o : Support φ m n label,
          diagramExpression (remainingPower L φ m n hn o.val) (StaircaseYoungDiagramsR2.staircase a) := by
  rw [product_support L φ m n Q hφ hQ hm hfinite label a hshape, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  apply keep_schur_identity L φ Q hφ hQ m hm hfinite n hn o.val
  have hb := support_capacity L φ m n label o
  rw [hshape o.val o.property] at hb
  exact hb

end Dual

section Source
open StaircaseYoungDiagramsR2 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteFrobeniusPowerTransformR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open SourceUniformDualSupportR6 FiniteDualSchurPolynomialsR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0<a)

theorem linear_identity_projection (hstable : Stable (scalarFrobenius F L) k lam) :
    let n := rank k a
    let label := linearDualLabel F L p ψ k hkp lam a ha hstable
    keepVariables ℂ n {fixedAlphabet (scalarFrobenius F L) n (rank_pos ha) 1}
      (linearExpression F L n label) =
        ∏ o : Support (scalarFrobenius F L) (commonLevel n) n label,
          diagramExpression
            (remainingPower L (scalarFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
            (staircase a) := by
  exact keep_product_identity L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel (rank k a)) (commonLevel_pos (rank k a))
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) (rank k a) (rank_pos ha)
    (linearDualLabel F L p ψ k hkp lam a ha hstable) a
    (linear_dual_shape F L p ψ k hkp lam a ha hstable)

theorem unitary_identity_projection (hstable : Stable (inverseFrobenius F L) k lam) :
    let n := rank k a
    let label := unitaryDualLabel F L p ψ k hkp lam a ha hstable
    keepVariables ℂ n {fixedAlphabet (inverseFrobenius F L) n (rank_pos ha) 1}
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L n label) =
        (-1:ℂ)^(n/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
        ∏ o : Support (inverseFrobenius F L) (commonLevel n) n label,
          diagramExpression
            (remainingPower L (inverseFrobenius F L) (commonLevel n) n (rank_pos ha) o.val)
            (staircase a) := by
  dsimp only
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, map_smul,
    SourceUniformCharacteristicExpansionR6.unitary_signExponent F L p ψ k hkp lam a ha hstable]
  congr 1
  exact keep_product_identity L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel (rank k a)) (commonLevel_pos (rank k a))
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) (rank k a) (rank_pos ha)
    (unitaryDualLabel F L p ψ k hkp lam a ha hstable) a
    (unitary_dual_shape F L p ψ k hkp lam a ha hstable)

end Source
end Feit.SourceUniformIdentityProjectionR6
