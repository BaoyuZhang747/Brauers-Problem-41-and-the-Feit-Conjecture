import Feit.TorusFourierSupportProjectionR6
import Feit.CenteredScalarGreenSupportR6
import Feit.DeterminantScalarTorusR5

/-! The original scalar-block matrix value is the fixed normalized coordinate
of an explicit two-alphabet Newton determinant product. The actual minimal
characters, total-degree signs, dual labels and primary matrix index remain.
This is not a Pieri expansion or a nonzero eta_H pairing assertion. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe v
namespace Feit.CenteredScalarTwoAlphabetExpressionR6
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteFrobeniusPowerTransformR3
open FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open CenteredScalarGreenSupportR6 DeterminantScalarTorusR5
open FiniteNewtonDeterminantR3

variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 1 ≤ n)

omit [IsAlgClosed L] in
theorem scalarAlphabet_eq_fixedPair (x : Fˣ) :
    scalarAlphabet F L n x =
      fixedPair (scalarFrobenius F L) n hn (linearUnitsEquiv F L x) := by
  ext o
  rw [mem_scalarAlphabet]
  simp only [fixedPair, Finset.mem_insert, Finset.mem_singleton]
  have hx : (fixedAlphabet (scalarFrobenius F L) n hn (linearUnitsEquiv F L x)).val =
      CenteredScalarGreenSupportR6.scalarOrbit F L x := rfl
  have h1 : (fixedAlphabet (scalarFrobenius F L) n hn 1).val =
      CenteredScalarGreenSupportR6.scalarOrbit F L 1 := by
    change Quotient.mk _ (1 : Lˣ) = Quotient.mk _ (Units.map (algebraMap F L).toMonoidHom 1)
    rw [map_one]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (h.trans hx.symm))
    · exact Or.inr (Subtype.ext (h.trans h1.symm))
  · rintro (h | h)
    · exact Or.inl ((congrArg Subtype.val h).trans hx)
    · exact Or.inr ((congrArg Subtype.val h).trans h1)

def linearTwoPower (x : Fˣ) (o : LinearDualOrbits F L n) (j : ℕ) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  twoAlphabetPower L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    n hn (linearUnitsEquiv F L x) o j

theorem keep_linearPower (x : Fˣ) (hx : x ≠ 1) (o : LinearDualOrbits F L n) (j : ℕ) :
    keepVariables ℂ n (scalarAlphabet F L n x) (linearPower F L n o j) =
      linearTwoPower F L n hn x o j := by
  rw [scalarAlphabet_eq_fixedPair F L n hn x]
  have hc : linearUnitsEquiv F L x ≠ 1 := by
    intro h
    apply hx
    exact (linearUnitsEquiv F L).injective (h.trans (map_one _).symm)
  exact keep_power_fixedPair L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun y => by simpa only [zpow_natCast] using linear_apply F L y)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    n hn (linearUnitsEquiv F L x) hc o j

theorem projected_linearExpression_two (x : Fˣ) (hx : x ≠ 1) (lam : LinearLabels F L n) :
    (keepVector ℂ (linearDegree F L (n := n)) n n (scalarAlphabet F L n x)
      (linearVector F L n lam)).val =
        ∏ o, diagramExpression (linearTwoPower F L n hn x o) (lam.val o).transpose := by
  rw [FiniteDualGreenSupportProjectionR6.projected_linearExpression]
  simp_rw [keep_linearPower F L n hn x hx]

def linearTwoVector (x : Fˣ) (hx : x ≠ 1) (lam : LinearLabels F L n) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (linearDegree F L (n := n)) n n :=
  ⟨∏ o, diagramExpression (linearTwoPower F L n hn x o) (lam.val o).transpose, by
    rw [← projected_linearExpression_two F L n hn x hx lam]
    exact (keepVector ℂ (linearDegree F L (n := n)) n n (scalarAlphabet F L n x)
      (linearVector F L n lam)).property⟩

theorem linearTwoVector_eq_keep (x : Fˣ) (hx : x ≠ 1) (lam : LinearLabels F L n) :
    linearTwoVector F L n hn x hx lam =
      keepVector ℂ (linearDegree F L (n := n)) n n (scalarAlphabet F L n x)
        (linearVector F L n lam) :=
  Subtype.ext (projected_linearExpression_two F L n hn x hx lam).symm

open CenteredJordanSumR2 CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

omit n hn in
theorem shifted_linearValue_twoAlphabet (hcard : 1 ≤ Fintype.card (Index lengths))
    (lam : LinearLabels F L (Fintype.card (Index lengths)))
    (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam
      (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val) =
      (linearBasis h hb F L (Fintype.card (Index lengths))).repr
        (linearTwoVector F L (Fintype.card (Index lengths)) hcard x hx lam)
        (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan
          (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val)) := by
  rw [linearTwoVector_eq_keep]
  exact shifted_linearValue_projection F L lengths s₀ hJordan h hb lam x u

end Feit.CenteredScalarTwoAlphabetExpressionR6
