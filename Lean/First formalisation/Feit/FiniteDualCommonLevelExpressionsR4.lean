import Feit.FiniteTorusCommonLevelSchurR4

/-! Linear and unitary Fourier--Schur expressions at every positive multiple
of n!. These are literal products using that level's actual minimal dual
characters. Equality with the original constructions is proved for both
direct Schur indices and usual Weyl (transposed) indices, with the GU sign. -/

noncomputable section
namespace Feit.FiniteDualCommonLevelExpressionsR4
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3 FiniteTorusCommonLevelLabelsR3
open FiniteTorusCommonLevelPowersR4 FiniteTorusCommonLevelSchurR4
open FiniteDualOrbitPowersR3 FiniteDualSchurPolynomialsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n M : ℕ) (hM : 0 < M)

def linearPowerAt (o : BoundedDualOrbits (scalarFrobenius F L) M ℂ n) (j : ℕ) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  power L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) M hM
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) n o j

def unitaryPowerAt (o : BoundedDualOrbits (inverseFrobenius F L) M ℂ n) (j : ℕ) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  power L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) M hM
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) n o j

def linearProductAt (τ : YoungDiagram → YoungDiagram) (lam : LinearLabelsAt F L n M hM) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ := by
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) M hM n τ lam

def unitaryProductAt (τ : YoungDiagram → YoungDiagram) (lam : UnitaryLabelsAt F L n M hM) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ := by
  letI : Finite (fixedTorus (inverseFrobenius F L) M) :=
    (unitary_finite_periodic F L M hM).to_subtype
  exact signedProduct L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) M hM n τ lam

def linearExpressionAt (lam : LinearLabelsAt F L n M hM) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  linearProductAt F L n M hM YoungDiagram.transpose lam

def unitaryExpressionAt (lam : UnitaryLabelsAt F L n M hM) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  unitaryProductAt F L n M hM YoungDiagram.transpose lam

variable (hdiv : commonLevel n ∣ M)

theorem linearPowerAt_equiv (o : LinearDualOrbits F L n) (j : ℕ) :
    linearPowerAt F L n M hM (linearEquiv F L n M hM hdiv o) j = linearPower F L n o j :=
  power_boundedEquiv L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn) _ o j

theorem unitaryPowerAt_equiv (o : UnitaryDualOrbits F L n) (j : ℕ) :
    unitaryPowerAt F L n M hM (unitaryEquiv F L n M hM hdiv o) j = unitaryPower F L n o j :=
  power_boundedEquiv L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn) _ o j

theorem linearProductAt_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : LinearLabels F L n) :
    linearProductAt F L n M hM τ (linearLabelsEquiv F L n M hM hdiv lam) =
      linearProductAt F L n (commonLevel n) (commonLevel_pos n) τ lam := by
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact product_labelsEquiv L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) _ (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn) τ lam

theorem unitaryProductAt_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : UnitaryLabels F L n) :
    unitaryProductAt F L n M hM τ (unitaryLabelsEquiv F L n M hM hdiv lam) =
      unitaryProductAt F L n (commonLevel n) (commonLevel_pos n) τ lam := by
  letI : Finite (fixedTorus (inverseFrobenius F L) M) :=
    (unitary_finite_periodic F L M hM).to_subtype
  exact signedProduct_labelsEquiv L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) _ (commonLevel n) M n (commonLevel_pos n) hM hdiv
    (fun _ hd hdn => Nat.dvd_factorial hd hdn) τ lam

theorem linearDirectAt_labelsEquiv (alpha : LinearLabels F L n) :
    linearProductAt F L n M hM id (linearLabelsEquiv F L n M hM hdiv alpha) =
      linearSchurProduct F L n alpha :=
  linearProductAt_labelsEquiv F L n M hM hdiv id alpha

theorem unitaryDirectAt_labelsEquiv (alpha : UnitaryLabels F L n) :
    unitaryProductAt F L n M hM id (unitaryLabelsEquiv F L n M hM hdiv alpha) =
      directUnitaryExpression F L n alpha :=
  unitaryProductAt_labelsEquiv F L n M hM hdiv id alpha

theorem linearExpressionAt_labelsEquiv (lam : LinearLabels F L n) :
    linearExpressionAt F L n M hM (linearLabelsEquiv F L n M hM hdiv lam) =
      linearExpression F L n lam :=
  linearProductAt_labelsEquiv F L n M hM hdiv YoungDiagram.transpose lam

theorem unitaryExpressionAt_labelsEquiv (lam : UnitaryLabels F L n) :
    unitaryExpressionAt F L n M hM (unitaryLabelsEquiv F L n M hM hdiv lam) =
      unitaryExpression F L n lam :=
  unitaryProductAt_labelsEquiv F L n M hM hdiv YoungDiagram.transpose lam

end Feit.FiniteDualCommonLevelExpressionsR4
