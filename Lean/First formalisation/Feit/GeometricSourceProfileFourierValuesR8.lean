import Feit.GeometricSourceTorusTermsR6
import Feit.FiniteDualGreenMatrixValuesR4

/-! The actual profile Fourier numerator in the constructed normalized
Hall--Littlewood coordinate space, evaluated at actual finite matrix primary
indices. These are raw Fourier values: the per-cycle Fourier signs are
already present, but no additional toral-column sign is inserted. No equality
with a published Deligne--Lusztig column or character is assumed or asserted.
-/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceProfileFourierValuesR8
open GeometricSourceTorusTermsR6 FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 FiniteDualOrbitPowersR3
open FiniteFrobeniusPowerTransformR3
open FiniteDualGreenCoordinatesR3 MultialphabetSymmetricCoordinatesR3
open FinitePrimaryBasisIndicesR3 FiniteGreenMatrixValuesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

section Vectors
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

def linearExpression (mu : LinearLabels F L n) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  fourierExpression L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) n mu

def unitaryExpression (mu : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  fourierExpression L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) (unitary_power_conditions F)
    (commonLevel n) (commonLevel_pos n)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) n mu

theorem linearExpression_product (mu : LinearLabels F L n) :
    linearExpression F L n mu = ∏ c : Cycle (scalarFrobenius F L) (commonLevel n) n mu,
      linearPower F L n c.1 (cycleLength _ _ _ mu c) := rfl

theorem unitaryExpression_product (mu : UnitaryLabels F L n) :
    unitaryExpression F L n mu = ∏ c : Cycle (inverseFrobenius F L) (commonLevel n) n mu,
      unitaryPower F L n c.1 (cycleLength _ _ _ mu c) := rfl

def linearVector (mu : LinearLabels F L n) :
    space ℂ (linearDegree F L (n := n)) n n :=
  ⟨linearExpression F L n mu,
    fourierExpression_weighted _ _ _ _ _ _ _ _ _ mu,
    fun s => rename_fourierExpression _ _ _ _ _ _ _ _ _ mu s⟩

def unitaryVector (mu : UnitaryLabels F L n) :
    space ℂ (unitaryDegree F L (n := n)) n n :=
  ⟨unitaryExpression F L n mu,
    fourierExpression_weighted _ _ _ _ _ _ _ _ _ mu,
    fun s => rename_fourierExpression _ _ _ _ _ _ _ _ _ mu s⟩

@[simp] theorem linearVector_val (mu : LinearLabels F L n) :
    (linearVector F L n mu).val = linearExpression F L n mu := rfl

@[simp] theorem unitaryVector_val (mu : UnitaryLabels F L n) :
    (unitaryVector F L n mu).val = unitaryExpression F L n mu := rfl

end Vectors

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Coordinates
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance linearOrbitDecidable : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance unitaryOrbitDecidable : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

def linearCoordinate (mu : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) : ℂ :=
  (linearBasis h hb F L n).repr (linearVector F L n mu) i

def unitaryCoordinate (mu : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) : ℂ :=
  (unitaryBasis h hb F L n).repr (unitaryVector F L n mu) i

theorem linear_expansion (mu : LinearLabels F L n) :
    ∑ i, linearCoordinate h hb F L n mu i • linearBasis h hb F L n i =
      linearVector F L n mu := by
  classical
  exact (linearBasis h hb F L n).sum_repr _

theorem unitary_expansion (mu : UnitaryLabels F L n) :
    ∑ i, unitaryCoordinate h hb F L n mu i • unitaryBasis h hb F L n i =
      unitaryVector F L n mu := by
  classical
  exact (unitaryBasis h hb F L n).sum_repr _

end Coordinates

section Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{0,0})
  {I : Type} [Fintype I] [DecidableEq I]

def linearValue (mu : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) : ℂ :=
  linearCoordinate h hb F L (Fintype.card I) mu (linearIndex F L hJordan g)

theorem linearValue_conjugate (mu : LinearLabels F L (Fintype.card I))
    (c g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan mu (c*g*c⁻¹) =
      linearValue h hb F L hJordan mu g := by
  unfold linearValue
  rw [linearIndex_conjugate]

def linearValueN (n : ℕ) (mu : LinearLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) : ℂ :=
  linearValue h hb F L hJordan
    (cast (congrArg (LinearLabels F L) (Fintype.card_fin n).symm) mu) g

theorem linearValueN_conjugate (n : ℕ) (mu : LinearLabels F L n)
    (c g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearValueN h hb F L hJordan n mu (c*g*c⁻¹) =
      linearValueN h hb F L hJordan n mu g :=
  linearValue_conjugate h hb F L hJordan _ c g

end Linear

section Unitary
variable (F : Type) [Field F] [Finite F] (K : Type) [Field K] [Algebra F K]
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{0,0}) (n : ℕ)

def unitaryValue (mu : UnitaryLabels F L n) (g : standardGU F K hquad n) : ℂ :=
  unitaryCoordinate h hb F L n mu (standardIndex F K L hquad e hJordan n g)

theorem unitaryValue_conjugate (mu : UnitaryLabels F L n)
    (c g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n mu (c*g*c⁻¹) =
      unitaryValue h hb F K L hquad e hJordan n mu g := by
  unfold unitaryValue
  rw [standardIndex_conjugate]

end Unitary
end Feit.GeometricSourceProfileFourierValuesR8
