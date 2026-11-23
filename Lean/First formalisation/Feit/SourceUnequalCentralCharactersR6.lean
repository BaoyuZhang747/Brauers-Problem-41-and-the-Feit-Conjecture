import Feit.SourceUnequalCentralExponentR6
import Feit.SourceUnequalActualAdamsR6
import Feit.SourceUniformScalarArithmeticR6
import Feit.FullGreenScalarValuesR6

/-! Actual canonical unequal GL/GU scalar character values with the source
central exponent. The original finite fields, same psi and GU embedding
are retained. The only normalization is the source choice of lambda.
No character-value or central-weight equality is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnequalCentralCharactersR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCharacterFourierR3 SourceUnequalActualAdamsR6
open SourceUnequalCentralExponentR6 SourceUniformScalarArithmeticR6
open SourceScalarDeterminantBridgeR5 FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open ScalarRootJoinCongruenceR3 FullGreenFormulaCharactersR4
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open DeterminantScalarTorusR5
open FiniteDualOrbitPowersR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℤ)

local instance : NeZero (Nat.card F-1) := ⟨(linear_modulus_pos F).ne'⟩
local instance : NeZero (Nat.card F+1) := ⟨(unitary_modulus_pos F).ne'⟩

include hq in
theorem linear_weight (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    FullGreenScalarValuesR6.linearWeight F L (rank k a b) c
      (linearLabel F L p ψ k h2kp lam a b ha hb hstable) =
      ((ψ c.val).val:ℂ)^centralExponent (Nat.card F-1) k a b 1 t := by
  have he : Even (Nat.card F-1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hq
    have : 1<Nat.card F := Finite.one_lt_card
    omega)
  exact normalized_centralWeight F L p ψ (scalarFrobenius F L) k h2kp lam a b ha hb hstable
    (Nat.card F-1) 1 t he hnormalized (Nat.card F:ℤ) (linear_power F L)
    (linear_cast_zero F L) (linear_signed_modulus F) (linear_power_conditions F) c

include hq in
theorem unitary_weight (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    FullGreenScalarValuesR6.unitaryWeight F L (rank k a b) c
      (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable) =
      ((ψ c.val).val:ℂ)^centralExponent (Nat.card F+1) k a b (-1) t := by
  have he : Even (Nat.card F+1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hq
    omega)
  exact normalized_centralWeight F L p ψ (inverseFrobenius F L) k h2kp lam a b ha hb hstable
    (Nat.card F+1) (-1) t he hnormalized (-(Nat.card F:ℤ)) (unitary_power F L)
    (unitary_cast_zero F L) (unitary_signed_modulus F) (unitary_power_conditions F) c

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

include hq in
theorem linear_scalar_value
    (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hbasis hJordan)
    (hstable : Stable (scalarFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t) (x : Fˣ) :
    linearCharacter h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb)
      (linearLabel F L p ψ k h2kp lam a b ha hb hstable)
      (Matrix.GeneralLinearGroup.scalar (Fin (rank k a b)) x) =
      ((ψ (linearUnitsEquiv F L x).val).val:ℂ)^centralExponent (Nat.card F-1) k a b 1 t *
        (linearCharacter h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb)
          (linearLabel F L p ψ k h2kp lam a b ha hb hstable)).degree := by
  rw [FullGreenScalarValuesR6.linearCharacter_scalar,
    linear_weight F L p ψ k h2kp hq lam a b ha hb t hstable hnormalized]

include hq in
theorem unitary_scalar_value (K : Type) [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
    (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hbasis hJordan)
    (hstable : Stable (inverseFrobenius F L) k lam)
    (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F+1) (-1) t)
    (x : normOneUnits F K hquad) :
    unitaryCharacter h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb)
      (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable)
      (ScalarPrimaryIndicesR6.standardScalar F K hquad (rank k a b) x) =
      ((ψ (unitaryUnitsEquiv F L K hquad e x).val).val:ℂ)^centralExponent (Nat.card F+1) k a b (-1) t *
        (unitaryCharacter h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb)
          (unitaryLabel F L p ψ k h2kp lam a b ha hb hstable)).degree := by
  rw [FullGreenScalarValuesR6.unitaryCharacter_scalar,
    unitary_weight F L p ψ k h2kp hq lam a b ha hb t hstable hnormalized]

end Feit.SourceUnequalCentralCharactersR6
