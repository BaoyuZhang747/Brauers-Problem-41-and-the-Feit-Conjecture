import Feit.FiniteDualScalarExpressionsR6
import Feit.ScalarPrimaryIndicesR6
import Feit.FullGreenFormulaCharactersR4

/-! Actual fixed-character Green values under scalar multiplication. Literal
matrix primary indices are transported through the proved outer-alphabet
permutation. The derived eigenvalue is the product of actual minimal-character
values; no scalar-value formula or label twist is an input. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
universe u v w t
namespace Feit.FullGreenScalarValuesR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteDualScalarExpressionsR6 ScalarOrbitTranslationR6 MultialphabetPermutationR6
open FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3
open MultialphabetSymmetricCoordinatesR3 ScalarPrimaryIndicesR6 DeterminantScalarTorusR5

section Coordinates
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

def linearWeight (c : fixedTorus (scalarFrobenius F L) 1) (lam : LinearLabels F L n) : ℂ :=
  centralWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n c lam

def unitaryWeight (c : fixedTorus (inverseFrobenius F L) 1) (lam : UnitaryLabels F L n) : ℂ :=
  centralWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n) n c lam

theorem linearVector_scalar (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearLabels F L n) :
    permute (linearDegree F L) n n (boundedEquiv (scalarFrobenius F L) n c⁻¹)
      (boundedEquiv_degree _ _ _) h hb (algebraMap ℚ ℂ)
      (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
      (linearVector F L n lam) = linearWeight F L n c lam • linearVector F L n lam := by
  apply Subtype.ext
  exact product_scalar L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n) n
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) c lam

theorem unitaryVector_scalar (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryLabels F L n) :
    permute (unitaryDegree F L) n n (boundedEquiv (inverseFrobenius F L) n c⁻¹)
      (boundedEquiv_degree _ _ _) h hb (algebraMap ℚ ℂ)
      (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
      (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam) =
      unitaryWeight F L n c lam • unitaryVector F L n lam := by
  apply Subtype.ext
  exact signedProduct_scalar L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n) n
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) c lam

theorem linearCoordinate_scalar (c : fixedTorus (scalarFrobenius F L) 1)
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n lam i = linearWeight F L n c lam *
      linearCoordinate h hb F L n lam (indexMap (linearDegree F L) n n
        (boundedEquiv (scalarFrobenius F L) n c⁻¹) (boundedEquiv_degree _ _ _) i) := by
  have hh := coefficients_permute (linearDegree F L) n n
    (boundedEquiv (scalarFrobenius F L) n c⁻¹) (boundedEquiv_degree _ _ _)
    h hb (algebraMap ℚ ℂ) (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (fieldCard_ne_zero F) (linearVector F L n lam) i
  rw [linearVector_scalar, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
  exact hh.symm

theorem unitaryCoordinate_scalar (c : fixedTorus (inverseFrobenius F L) 1)
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n lam i = unitaryWeight F L n c lam *
      unitaryCoordinate h hb F L n lam (indexMap (unitaryDegree F L) n n
        (boundedEquiv (inverseFrobenius F L) n c⁻¹) (boundedEquiv_degree _ _ _) i) := by
  have hh := coefficients_permute (unitaryDegree F L) n n
    (boundedEquiv (inverseFrobenius F L) n c⁻¹) (boundedEquiv_degree _ _ _)
    h hb (algebraMap ℚ ℂ) (fun o => (unitaryDegree_bounds F L o).1)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam) i
  rw [unitaryVector_scalar, map_smul, Finsupp.smul_apply, smul_eq_mul] at hh
  exact hh.symm

end Coordinates

section Values
open FiniteDualGreenMatrixValuesR4 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linearValue_scalar (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hJordan : NilpotentJordanBasisInput.{u,max u v})
    {I : Type v} [Fintype I] [DecidableEq I] (lam : LinearLabels F L (Fintype.card I))
    (x : Fˣ) (g : (Matrix I I F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam
      (Matrix.GeneralLinearGroup.scalar I x*g) =
      linearWeight F L (Fintype.card I) (linearUnitsEquiv F L x) lam *
        FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam g := by
  unfold FiniteDualGreenMatrixValuesR4.linearValue
  rw [linearCoordinate_scalar h hb F L _ (linearUnitsEquiv F L x),
    linearIndex_scalar_pullback]

theorem linearValueN_scalar (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hJordan : NilpotentJordanBasisInput.{0,0}) (n : ℕ) (lam : LinearLabels F L n)
    (x : Fˣ) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearValueN h hb F L hJordan n lam (Matrix.GeneralLinearGroup.scalar (Fin n) x*g) =
      linearWeight F L n (linearUnitsEquiv F L x) lam * linearValueN h hb F L hJordan n lam g := by
  unfold linearValueN
  rw [linearValue_scalar]
  congr 1
  exact Eq.rec (motive := fun m hm =>
    linearWeight F L m (linearUnitsEquiv F L x)
      (cast (congrArg (LinearLabels F L) hm) lam) =
      linearWeight F L n (linearUnitsEquiv F L x) lam) rfl (Fintype.card_fin n).symm

theorem unitaryValue_scalar (F : Type w) [Field F] [Finite F]
    (K : Type t) [Field K] [Algebra F K] (L : Type u) [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ) (lam : UnitaryLabels F L n)
    (x : normOneUnits F K hquad) (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam
      (standardScalar F K hquad n x*g) =
      unitaryWeight F L n (unitaryUnitsEquiv F L K hquad e x) lam *
        FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold FiniteDualGreenMatrixValuesR4.unitaryValue
  rw [unitaryCoordinate_scalar h hb F L _ (unitaryUnitsEquiv F L K hquad e x),
    standardIndex_scalar_pullback]

end Values

section Characters
open FullGreenFormulaCharactersR4 FullGreenCharacterFormulaInputR4
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

theorem linearCharacter_scalar (hGL : LinearCharacterFormulaInput h hb hJordan)
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ) (hn : 0 < n) (lam : LinearLabels F L n) (x : Fˣ) :
    linearCharacter h hb hJordan hGL F L n hn lam (Matrix.GeneralLinearGroup.scalar (Fin n) x) =
      linearWeight F L n (linearUnitsEquiv F L x) lam *
        (linearCharacter h hb hJordan hGL F L n hn lam).degree := by
  have hh := linearValueN_scalar h hb F L hJordan n lam x 1
  rw [mul_one] at hh
  change linearCharacter h hb hJordan hGL F L n hn lam _ =
    linearWeight F L n (linearUnitsEquiv F L x) lam *
      linearCharacter h hb hJordan hGL F L n hn lam 1 at hh
  rw [Irr.apply_one] at hh
  exact hh

theorem unitaryCharacter_scalar (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n) (x : normOneUnits F K hquad) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam (standardScalar F K hquad n x) =
      unitaryWeight F L n (unitaryUnitsEquiv F L K hquad e x) lam *
        (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).degree := by
  have hh := unitaryValue_scalar h hb F K L hquad e hJordan n lam x 1
  rw [mul_one] at hh
  change unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam _ =
    unitaryWeight F L n (unitaryUnitsEquiv F L K hquad e x) lam *
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam 1 at hh
  rw [Irr.apply_one] at hh
  exact hh

end Characters
end Feit.FullGreenScalarValuesR6
