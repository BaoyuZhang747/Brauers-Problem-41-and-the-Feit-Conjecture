import Feit.CenteredUnitaryScalarGreenSupportR6
import Feit.TorusFourierSupportProjectionR6

/-! The actual signed-unitary scalar-block value, transported through the
constructed standard isometry, is a fixed normalized coordinate of the explicit
two-alphabet polynomial. Both inverse-Frobenius and global unitary signs remain.
No allocation, eta_H pairing value or rational branching line is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe v
namespace Feit.CenteredUnitaryTwoAlphabetExpressionR6
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3
open FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open CenteredUnitaryScalarGreenSupportR6 DeterminantScalarTorusR5
open CenteredUnitaryScalarCentralizerR3 FiniteNewtonDeterminantR3
open CenteredStandardUnitaryGroupR3 FiniteGreenMatrixValuesR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  (L : Type v) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L) (n : ℕ) (hn : 1 ≤ n)

omit [IsAlgClosed L] in
theorem scalarAlphabet_eq_fixedPair (x : normOneUnits F K hquad) :
    scalarAlphabet F K hquad L e n x =
      fixedPair (inverseFrobenius F L) n hn (unitaryUnitsEquiv F L K hquad e x) := by
  ext o
  rw [mem_scalarAlphabet]
  simp only [fixedPair, Finset.mem_insert, Finset.mem_singleton]
  have hx : (fixedAlphabet (inverseFrobenius F L) n hn
      (unitaryUnitsEquiv F L K hquad e x)).val = scalarOrbit F K hquad L e x := rfl
  have h1 : (fixedAlphabet (inverseFrobenius F L) n hn 1).val =
      scalarOrbit F K hquad L e 1 := by
    change Quotient.mk _ (1 : Lˣ) = Quotient.mk _ (Units.map e.toRingHom.toMonoidHom 1)
    rw [map_one]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (h.trans hx.symm))
    · exact Or.inr (Subtype.ext (h.trans h1.symm))
  · rintro (h | h)
    · exact Or.inl ((congrArg Subtype.val h).trans hx)
    · exact Or.inr ((congrArg Subtype.val h).trans h1)

def unitaryTwoPower (x : normOneUnits F K hquad) (o : UnitaryDualOrbits F L n) (j : ℕ) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  twoAlphabetPower L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n)
    n hn (unitaryUnitsEquiv F L K hquad e x) o j

theorem keep_unitaryPower (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (o : UnitaryDualOrbits F L n) (j : ℕ) :
    keepVariables ℂ n (scalarAlphabet F K hquad L e n x) (unitaryPower F L n o j) =
      unitaryTwoPower F K hquad L e n hn x o j := by
  rw [scalarAlphabet_eq_fixedPair F K hquad L e n hn x]
  have hc : unitaryUnitsEquiv F L K hquad e x ≠ 1 := by
    intro h
    exact hx ((unitaryUnitsEquiv F L K hquad e).injective (h.trans (map_one _).symm))
  exact keep_power_fixedPair L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    n hn (unitaryUnitsEquiv F L K hquad e x) hc o j

theorem projected_unitaryExpression_two (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (lam : UnitaryLabels F L n) :
    (keepVector ℂ (unitaryDegree F L (n := n)) n n (scalarAlphabet F K hquad L e n x)
      (unitaryVector F L n lam)).val =
        (-1:ℂ)^unitarySignExponent F L n lam •
          ∏ o, diagramExpression (unitaryTwoPower F K hquad L e n hn x o)
            (lam.val o).transpose := by
  rw [FiniteDualGreenSupportProjectionR6.projected_unitaryExpression]
  simp_rw [keep_unitaryPower F K hquad L e n hn x hx]

def unitaryTwoVector (x : normOneUnits F K hquad) (hx : x ≠ 1) (lam : UnitaryLabels F L n) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (unitaryDegree F L (n := n)) n n :=
  ⟨(-1:ℂ)^unitarySignExponent F L n lam •
    ∏ o, diagramExpression (unitaryTwoPower F K hquad L e n hn x o) (lam.val o).transpose, by
    rw [← projected_unitaryExpression_two F K hquad L e n hn x hx lam]
    exact (keepVector ℂ (unitaryDegree F L (n := n)) n n (scalarAlphabet F K hquad L e n x)
      (unitaryVector F L n lam)).property⟩

theorem unitaryTwoVector_eq_keep (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (lam : UnitaryLabels F L n) :
    unitaryTwoVector F K hquad L e n hn x hx lam =
      keepVector ℂ (unitaryDegree F L (n := n)) n n (scalarAlphabet F K hquad L e n x)
        (unitaryVector F L n lam) :=
  Subtype.ext (projected_unitaryExpression_two F K hquad L e n hn x hx lam).symm

open CenteredJordanSumR2 CenteredUnitaryScalarPairR6
variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

omit F K hquad L e n hn hJordan h hb in
include hp s₀ in
theorem dimension_pos : 1 ≤ ∑ s, lengths s :=
  (hp s₀).trans_le (Finset.single_le_sum (fun s _ => Nat.zero_le (lengths s)) (Finset.mem_univ s₀))

omit n hn in
theorem shifted_unitaryValue_twoAlphabet (lam : UnitaryLabels F L (∑ s, lengths s))
    (x : normOneUnits F K hquad) (hx : x ≠ 1) (u : ProductFirst F K hquad lengths s₀) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan (∑ s, lengths s) lam
      (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u)) =
      (unitaryBasis h hb F L (∑ s, lengths s)).repr
        (unitaryTwoVector F K hquad L e (∑ s, lengths s) (dimension_pos lengths s₀ hp) x hx lam)
        (standardIndex F K L hquad e hJordan (∑ s, lengths s)
          (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u))) := by
  rw [unitaryTwoVector_eq_keep]
  exact shifted_unitaryValue_projection F K hquad lengths s₀ hp L e hJordan h hb lam x u

end Feit.CenteredUnitaryTwoAlphabetExpressionR6
