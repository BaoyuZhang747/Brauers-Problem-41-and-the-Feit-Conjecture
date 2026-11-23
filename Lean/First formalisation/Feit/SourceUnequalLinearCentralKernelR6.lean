import Feit.ClassicalCenterEmbeddingR6
import Feit.SourceUnequalCentralCharactersR6
import Feit.ConstituentCentralCharacterR6

/-! The actual whole-center character and kernel of every SL constituent
of the original unequal full Green character. The source exponent is
derived by the scalar-value theorem, not supplied as a comparison premise. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnequalLinearCentralKernelR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteMatrixPrimaryOrbitsR3 SourceUnequalActualAdamsR6
open FullGreenFormulaCharactersR4 SourceUnequalCentralExponentR6
open SourceUnequalCentralCharactersR6 SourceUniformScalarArithmeticR6
open FiniteCyclicPowerKernelR6 ClassicalCenterEmbeddingR6
open DeterminantScalarTorusR5
open ScalarRootJoinCongruenceR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (hq : Odd (Nat.card F))
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b) (t : ℤ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hbasis hJordan)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hnormalized : (ψ lam).val=chosenRoot k (Nat.card F-1) 1 t)

local notation "N" => rank k a b
local notation "ρ" => linearCharacter h hbasis hJordan hGL F L N (rank_pos ha hb)
  (linearLabel F L p ψ k h2kp lam a b ha hb hstable)
local notation "E" => centralExponent (Nat.card F-1) k a b 1 t

include hq hnormalized in
theorem centralCharacter_eq (χ : Irr (Matrix.SpecialLinearGroup (Fin N) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ ρ)
    (z : Subgroup.center (Matrix.SpecialLinearGroup (Fin N) F)) :
    χ.realization.centralCharacter z=
      linearPsi F L p ψ N (linearCenterEquiv F N (rank_pos ha hb) z)^E := by
  let x := (linearCenterEquiv F N (rank_pos ha hb) z).val
  let w := linearAmbientCenter F N x
  rw [ConstituentCentralCharacterR6.centralCharacter_eq Matrix.SpecialLinearGroup.toGL χ ρ hAbove z w
    (linear_center_toGL F N (rank_pos ha hb) z)]
  apply Units.ext
  rw [OrdinaryIrreducibleCharacter.centralCharacter_coe_eq_character_div_degree,(ρ).realization_character,
    Units.val_zpow_eq_zpow_val]
  change ρ (Matrix.GeneralLinearGroup.scalar (Fin N) x)/((ρ).degree:ℂ)=
    ((ψ (linearUnitsEquiv F L x).val).val:ℂ)^E
  rw [linear_scalar_value F L p ψ k h2kp hq lam a b ha hb t h hbasis hJordan hGL hstable hnormalized x]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr ((ρ).degree_pos.ne'))

include hq hnormalized in
theorem central_kernel_card (χ : Irr (Matrix.SpecialLinearGroup (Fin N) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ ρ) :
    Nat.card χ.realization.centralCharacter.ker=
      Nat.gcd (Nat.gcd N (Nat.card F-1)) (E).natAbs := by
  rw [kernel_card_of_values (linearCenterEquiv F N (rank_pos ha hb))
    (linearPsi F L p ψ N) (linearPsi_injective F L p ψ N)
    χ.realization.centralCharacter E
    (centralCharacter_eq F L p ψ k h2kp hq lam a b ha hb t h hbasis hJordan hGL hstable hnormalized χ hAbove)]
  rw [← Nat.card_congr (linearCenterEquiv F N (rank_pos ha hb)).toEquiv,
    linear_center_card F N (rank_pos ha hb)]

end Feit.SourceUnequalLinearCentralKernelR6
