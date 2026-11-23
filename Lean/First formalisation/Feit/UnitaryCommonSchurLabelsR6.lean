import Feit.UnitaryPureHCIndexEquivR6
import Feit.FiniteDualSchurPolynomialsR3

/-! Every own-rank GU label on one literal doubled common-period scalar
torus, with a stable common finite alphabet. The equivalence uses actual
norm inflation and the original same-psi scalar duality. It retains the
transpose convention in ScalarOrbitSchurLabelsR6.ofIndex. No characteristic
product or HC comparison is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.UnitaryCommonSchurLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 BoundedPermutationOrbitsR3
open ActualSourceScalarLabelsR5

def period (N : ℕ) : ℕ := 2*commonLevel N

theorem period_pos (N : ℕ) : 0 < period N :=
  Nat.mul_pos (by decide) (commonLevel_pos N)

theorem factorial_dvd_period (N n : ℕ) (hn : n≤N) : commonLevel n ∣ period N :=
  (Nat.factorial_dvd_factorial hn).trans (dvd_mul_left _ _)

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

instance torusFinite (N : ℕ) : Finite (fixedTorus (inverseFrobenius F L) (period N)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (period_pos N)).to_subtype

abbrev permutation (N : ℕ) : Equiv.Perm (fixedTorus (inverseFrobenius F L) (period N)) :=
  (torusAutomorphism (inverseFrobenius F L) (period N)).toEquiv

instance orbitFintype (N : ℕ) : Fintype (Orbits (permutation F L N)) := Fintype.ofFinite _

abbrev Index (N n : ℕ) :=
  MultialphabetSchurBasisR6.Index (orbitDegree (permutation F L N)) N n

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (N n : ℕ) (hn : n≤N)

def labelEquiv : Index F L N n ≃ UnitaryLabels F L n :=
  ((ScalarOrbitSchurLabelsEquivR6.equiv (permutation F L N) N n hn).trans
    (SourceScalarDualOrbitsR5.labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) n)).trans
    (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L n (period N)
      (period_pos N) (factorial_dvd_period N n hn)).symm

theorem labelEquiv_at (i : Index F L N n) :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L n (period N)
      (period_pos N) (factorial_dvd_period N n hn)
      (labelEquiv F L p psi N n hn i) =
    SourceScalarDualOrbitsR5.labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) n
      (ScalarOrbitSchurLabelsR6.ofIndex (permutation F L N) N n i) :=
  Equiv.apply_symm_apply _ _

theorem labelEquiv_injective : Function.Injective (labelEquiv F L p psi N n hn) :=
  (labelEquiv F L p psi N n hn).injective

theorem labelEquiv_surjective : Function.Surjective (labelEquiv F L p psi N n hn) :=
  (labelEquiv F L p psi N n hn).surjective

def sign (i : Index F L N n) : ℂ :=
  (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L n
    (labelEquiv F L p psi N n hn i)

theorem sign_square (i : Index F L N n) :
    sign F L p psi N n hn i * sign F L p psi N n hn i = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

end Feit.UnitaryCommonSchurLabelsR6
