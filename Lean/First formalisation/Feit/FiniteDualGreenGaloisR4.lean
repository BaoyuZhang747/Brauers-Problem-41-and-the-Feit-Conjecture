import Feit.FiniteTorusGaloisSchurR4
import Feit.FiniteDualGreenMatrixValuesR4

/-! Galois covariance of the exact full-dual GL/GU formula: literal
Fourier--Schur expressions, normalized Hall--Littlewood coordinates, and
values at canonical actual matrix primary indices. The dual label action
is the proved actual character coefficient action. No character realization
or desired field equality is assumed. -/

noncomputable section
universe u v w t
namespace Feit.FiniteDualGreenGaloisR4
open FiniteTorusDualLabelsR3 FiniteTorusGaloisLabelsR4 FiniteTorusGaloisSchurR4
open FiniteDualOrbitPowersR3 FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteDualGreenMatrixValuesR4 FiniteGreenMatrixValuesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open MultialphabetSymmetricBaseChangeR3 FinitePrimaryBasisIndicesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

section Expressions
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

theorem linearExpression_galois (lam : LinearLabels F L n) :
    MvPolynomial.map σ.toRingHom (linearExpression F L n lam) =
      linearExpression F L n (linearLabels F L n σ lam) :=
  product_galois L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n σ
    YoungDiagram.transpose lam

theorem unitaryExpression_galois (lam : UnitaryLabels F L n) :
    MvPolynomial.map σ.toRingHom (unitaryExpression F L n lam) =
      unitaryExpression F L n (unitaryLabels F L n σ lam) :=
  signedProduct_galois L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n σ
    YoungDiagram.transpose lam

theorem linearVector_galois (lam : LinearLabels F L n) :
    mapCoefficients σ.toRingHom (linearVector F L n lam) =
      linearVector F L n (linearLabels F L n σ lam) := by
  apply Subtype.ext
  exact linearExpression_galois F L n σ lam

theorem unitaryVector_galois (lam : UnitaryLabels F L n) :
    mapCoefficients σ.toRingHom (unitaryVector F L n lam) =
      unitaryVector F L n (unitaryLabels F L n σ lam) := by
  apply Subtype.ext
  exact unitaryExpression_galois F L n σ lam

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linearCoordinate_galois (lam : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n (linearLabels F L n σ lam) i =
      σ (linearCoordinate h hb F L n lam i) := by
  unfold linearCoordinate
  rw [← linearVector_galois F L n σ lam]
  exact FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb
    (linearDegree F L (n := n)) n (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (fieldCard_ne_zero F) ℂ σ.toAlgHom (linearVector F L n lam) i

theorem unitaryCoordinate_galois (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n (unitaryLabels F L n σ lam) i =
      σ (unitaryCoordinate h hb F L n lam i) := by
  unfold unitaryCoordinate
  rw [← unitaryVector_galois F L n σ lam]
  exact FiniteGreenCoefficientExtensionR3.coefficients_algebraMap h hb
    (unitaryDegree F L (n := n)) n (fun o => (unitaryDegree_bounds F L o).1)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) ℂ σ.toAlgHom
    (unitaryVector F L n lam) i

end Expressions

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem linearValue_galois (lam : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan (linearLabels F L (Fintype.card I) σ lam) g =
      σ (linearValue h hb F L hJordan lam g) :=
  linearCoordinate_galois F L (Fintype.card I) σ h hb lam _

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem unitaryValue_galois (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n (unitaryLabels F L n σ lam) g =
      σ (unitaryValue h hb F K L hquad e hJordan n lam g) :=
  unitaryCoordinate_galois F L n σ h hb lam _

end Unitary
end Feit.FiniteDualGreenGaloisR4
