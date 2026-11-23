import Feit.BoundedPermutationOrbitsR3
import Feit.FiniteMatrixPrimaryOrbitsR3
import Feit.FiniteGreenAlphabetR3
import Mathlib.Algebra.Polynomial.Roots

/-! All scalar q- and inverse-q-Frobenius orbits of degree at most n form
actual finite alphabets. Finiteness is proved from roots of a nonzero power
polynomial, rather than from a supplied list of orbits or matrix eigenvalues.
The concrete Green numerator expressions below use precisely these alphabets.
No Hall--Littlewood coordinate extraction or character comparison is asserted.
-/

noncomputable section
namespace Feit.FiniteScalarFrobeniusOrbitsR3
open Function Polynomial BoundedPermutationOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3

section PowerBound
variable {L : Type*} [Field L] (φ : Equiv.Perm Lˣ) (q : ℕ)
    (hsquare : ∀ a : Lˣ, φ (φ a) = a ^ (q * q))

include hsquare in
theorem iterate_two_mul (r : ℕ) (a : Lˣ) :
    φ^[2 * r] a = a ^ ((q * q) ^ r) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, ih]
    have htwo : φ^[2] a = a ^ (q * q) := hsquare a
    rw [htwo, ← pow_mul, pow_succ, Nat.mul_comm (q * q)]

include hsquare in
theorem periodic_power_eq (r : ℕ) (a : Lˣ) (ha : IsPeriodicPt φ r a) :
    (a : L) ^ ((q * q) ^ r) = (a : L) := by
  have h := ha.const_mul 2
  change φ^[2 * r] a = a at h
  rw [iterate_two_mul φ q hsquare] at h
  exact congrArg (fun x : Lˣ => (x : L)) h

include hsquare in
theorem finite_periodic_points (hq : 1 < q) (r : ℕ) (hr : 0 < r) :
    Set.Finite {a : Lˣ | IsPeriodicPt φ r a} := by
  have hqq : 1 < q * q := by nlinarith
  have hp : (X ^ ((q * q) ^ r) - X : L[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero L (by omega) hqq
  have hroot := Polynomial.finite_setOfPred_isRoot hp
  have hpre : Set.Finite {a : Lˣ | Polynomial.IsRoot (X ^ ((q * q) ^ r) - X : L[X]) (a : L)} :=
    hroot.preimage (fun _ _ _ _ h => Units.ext h)
  apply hpre.subset
  intro a ha
  change Polynomial.IsRoot (X ^ ((q * q) ^ r) - X : L[X]) (a : L)
  simpa only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, sub_eq_zero] using periodic_power_eq φ q hsquare r a ha

end PowerBound

variable (F L : Type*) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_square (a : Lˣ) :
    scalarFrobenius F L (scalarFrobenius F L a) = a ^ (Nat.card F * Nat.card F) := by
  apply Units.ext
  change qFrobeniusEquiv F L (qFrobeniusEquiv F L (a : L)) =
    (a : L) ^ (Nat.card F * Nat.card F)
  rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, pow_mul]

theorem unitary_square (a : Lˣ) :
    inverseFrobenius F L (inverseFrobenius F L a) = a ^ (Nat.card F * Nat.card F) := by
  apply Units.ext
  simp only [inverseFrobenius_val, Units.val_pow_eq_pow_val, inv_pow, inv_inv, pow_mul]

theorem linear_finite_periodic (r : ℕ) (hr : 0 < r) :
    Set.Finite {a : Lˣ | IsPeriodicPt (scalarFrobenius F L).toEquiv r a} :=
  finite_periodic_points (scalarFrobenius F L).toEquiv (Nat.card F) (linear_square F L)
    Finite.one_lt_card r hr

theorem unitary_finite_periodic (r : ℕ) (hr : 0 < r) :
    Set.Finite {a : Lˣ | IsPeriodicPt (inverseFrobenius F L).toEquiv r a} :=
  finite_periodic_points (inverseFrobenius F L).toEquiv (Nat.card F) (unitary_square F L)
    Finite.one_lt_card r hr

/-- The full degree-bounded scalar orbit alphabets, not merely matrix support. -/
abbrev LinearOrbits (n : ℕ) := BoundedOrbits (scalarFrobenius F L).toEquiv n
abbrev UnitaryOrbits (n : ℕ) := BoundedOrbits (inverseFrobenius F L).toEquiv n

instance linear_finite (n : ℕ) : Finite (LinearOrbits F L n) :=
  finite_boundedOrbits _ n (linear_finite_periodic F L)

instance unitary_finite (n : ℕ) : Finite (UnitaryOrbits F L n) :=
  finite_boundedOrbits _ n (unitary_finite_periodic F L)

instance linear_fintype (n : ℕ) : Fintype (LinearOrbits F L n) := Fintype.ofFinite _
instance unitary_fintype (n : ℕ) : Fintype (UnitaryOrbits F L n) := Fintype.ofFinite _

def linearDegree {n : ℕ} (o : LinearOrbits F L n) : ℕ := degree _ o
def unitaryDegree {n : ℕ} (o : UnitaryOrbits F L n) : ℕ := degree _ o

theorem linearDegree_bounds {n : ℕ} (o : LinearOrbits F L n) :
    0 < linearDegree F L o ∧ linearDegree F L o ≤ n := o.property

theorem unitaryDegree_bounds {n : ℕ} (o : UnitaryOrbits F L n) :
    0 < unitaryDegree F L o ∧ unitaryDegree F L o ≤ n := o.property

/-- The actual rational Green numerator on the full linear orbit alphabets. -/
def linearExpression (n : ℕ) (lam : YoungDiagram) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℚ := by
  classical
  exact FiniteGreenAlphabetR3.usualExpression (linearDegree F L) n lam

/-- The actual rational TV numerator, including its usual-label transpose
and sign, on the full inverse-Frobenius orbit alphabets. -/
def unitaryExpression (n : ℕ) (lam : YoungDiagram) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℚ := by
  classical
  exact FiniteGreenAlphabetR3.unitaryExpression (unitaryDegree F L) n lam

end Feit.FiniteScalarFrobeniusOrbitsR3
