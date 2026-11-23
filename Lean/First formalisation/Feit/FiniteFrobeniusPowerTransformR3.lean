import Feit.FiniteScalarFrobeniusOrbitsR3
import Feit.BoundedOrbitFixedPointSumR3

/-! The actual scalar-torus power transform for the trivial dual orbit.
Inverse-q fixed points are exactly the roots of a^(q^r-(-1)^r)=1.
Grouping their finite sum by SameCycle gives the proved degree factors in
the concrete polynomial expression. No Green character comparison is an
input, and no symmetric-group character table is introduced. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteFrobeniusPowerTransformR3
open Function FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFieldFixedMatricesR3
open BoundedPermutationOrbitsR3 BoundedOrbitFixedPointSumR3 FiniteGreenAlphabetR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_apply (a : Lˣ) : scalarFrobenius F L a = a ^ Nat.card F := by
  apply Units.ext
  exact qFrobeniusEquiv_apply F L (a : L)

theorem unitary_apply (a : Lˣ) : inverseFrobenius F L a = a ^ (-(Nat.card F : ℤ)) := by
  apply Units.ext
  rw [inverseFrobenius_val]
  simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]

theorem linear_iterate (r : ℕ) (a : Lˣ) :
    (scalarFrobenius F L)^[r] a = a ^ (Nat.card F ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, linear_apply, ← pow_mul,
      pow_succ, Nat.mul_comm (Nat.card F)]

theorem unitary_iterate (r : ℕ) (a : Lˣ) :
    (inverseFrobenius F L)^[r] a = a ^ ((-(Nat.card F : ℤ)) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_zpow, unitary_apply, ← zpow_mul,
      pow_succ, mul_comm (-(Nat.card F : ℤ))]

/-- Literal split scalar torus equation, with a genuine integer exponent. -/
theorem linear_periodic_iff (r : ℕ) (a : Lˣ) :
    IsPeriodicPt (scalarFrobenius F L) r a ↔ a ^ ((Nat.card F : ℤ) ^ r - 1) = 1 := by
  change (scalarFrobenius F L)^[r] a = a ↔ _
  rw [linear_iterate, zpow_sub, zpow_one, ← Nat.cast_pow, zpow_natCast,
    mul_inv_eq_one]

/-- Literal TV scalar torus T_r, including odd r and characteristic two. -/
theorem unitary_periodic_iff (r : ℕ) (a : Lˣ) :
    IsPeriodicPt (inverseFrobenius F L) r a ↔
      a ^ ((Nat.card F : ℤ) ^ r - (-1 : ℤ) ^ r) = 1 := by
  change (inverseFrobenius F L)^[r] a = a ↔ _
  rw [unitary_iterate]
  rcases Nat.even_or_odd r with he | ho
  · rw [he.neg_pow, he.neg_one_pow, zpow_sub, zpow_one, mul_inv_eq_one]
  · rw [ho.neg_pow, ho.neg_one_pow, zpow_neg, sub_neg_eq_add, zpow_add,
      zpow_one, mul_eq_one_iff_eq_inv]
    exact inv_eq_iff_eq_inv

/-- Both realizations of T_r retain exactly the same scalar units. -/
def unitaryTorusEquiv (r : ℕ) :
    FixedPoints (inverseFrobenius F L).toEquiv r ≃
      {a : Lˣ // a ^ ((Nat.card F : ℤ) ^ r - (-1 : ℤ) ^ r) = 1} :=
  Equiv.subtypeEquivRight fun a => unitary_periodic_iff F L r a

def linearTorusEquiv (r : ℕ) :
    FixedPoints (scalarFrobenius F L).toEquiv r ≃
      {a : Lˣ // a ^ ((Nat.card F : ℤ) ^ r - 1) = 1} :=
  Equiv.subtypeEquivRight fun a => linear_periodic_iff F L r a

/-- Actual ungrouped scalar sum, in the full bounded linear orbit alphabets. -/
def linearPointSum (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℚ := by
  classical
  let : Finite (FixedPoints (scalarFrobenius F L).toEquiv r) :=
    (linear_finite_periodic F L r hr).to_subtype
  let : Fintype (FixedPoints (scalarFrobenius F L).toEquiv r) := Fintype.ofFinite _
  exact (-1 : ℚ) ^ (r - 1) • ∑ a : FixedPoints (scalarFrobenius F L).toEquiv r,
    alphabetPower n (fixedOrbit _ n r hr hrn a)
      (r / linearDegree F L (fixedOrbit _ n r hr hrn a))

/-- Actual ungrouped TV scalar sum, equivalently over its literal T_r. -/
def unitaryPointSum (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℚ := by
  classical
  let : Finite (FixedPoints (inverseFrobenius F L).toEquiv r) :=
    (unitary_finite_periodic F L r hr).to_subtype
  let : Fintype (FixedPoints (inverseFrobenius F L).toEquiv r) := Fintype.ofFinite _
  exact (-1 : ℚ) ^ (r - 1) • ∑ a : FixedPoints (inverseFrobenius F L).toEquiv r,
    alphabetPower n (fixedOrbit _ n r hr hrn a)
      (r / unitaryDegree F L (fixedOrbit _ n r hr hrn a))

theorem linearPointSum_eq_transformedPower (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    linearPointSum F L n r hr hrn = transformedPower (linearDegree F L) n r := by
  classical
  let : Finite (FixedPoints (scalarFrobenius F L).toEquiv r) :=
    (linear_finite_periodic F L r hr).to_subtype
  let : Fintype (FixedPoints (scalarFrobenius F L).toEquiv r) := Fintype.ofFinite _
  unfold linearPointSum transformedPower
  apply congrArg (fun x => (-1 : ℚ) ^ (r - 1) • x)
  simpa only [linearDegree, Nat.cast_smul_eq_nsmul] using
    sum_fixed_by_orbits (scalarFrobenius F L).toEquiv n r hr hrn
      (fun o => alphabetPower n o (r / linearDegree F L o))

theorem unitaryPointSum_eq_transformedPower (n r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    unitaryPointSum F L n r hr hrn = transformedPower (unitaryDegree F L) n r := by
  classical
  let : Finite (FixedPoints (inverseFrobenius F L).toEquiv r) :=
    (unitary_finite_periodic F L r hr).to_subtype
  let : Fintype (FixedPoints (inverseFrobenius F L).toEquiv r) := Fintype.ofFinite _
  unfold unitaryPointSum transformedPower
  apply congrArg (fun x => (-1 : ℚ) ^ (r - 1) • x)
  simpa only [unitaryDegree, Nat.cast_smul_eq_nsmul] using
    sum_fixed_by_orbits (inverseFrobenius F L).toEquiv n r hr hrn
      (fun o => alphabetPower n o (r / unitaryDegree F L o))

end Feit.FiniteFrobeniusPowerTransformR3
