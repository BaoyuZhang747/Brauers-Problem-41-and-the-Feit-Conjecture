import Feit.MatrixGraphFrobeniusR3
import Feit.AlgClosedScalarLangR3

/-! Literal prime-power coefficient Frobenius and graph on actual GL.
The field is algebraically closed of prime characteristic; no root identity
or Steinberg-map predicate is assumed. -/
noncomputable section
namespace Feit.MatrixPrimeFrobeniusR6
open MatrixGraphFrobeniusR3

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

def coefficientFrobenius (f : ℕ) : MulAut (Matrix I I L)ˣ :=
  coefficients (iterateFrobeniusEquiv L p f)

theorem coefficient_value (f : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (coefficientFrobenius I L p f g).val i j=g.val i j^(p^f) := rfl

theorem coefficient_inverse_value (f : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (coefficientFrobenius I L p f g).inv i j=g.inv i j^(p^f) := rfl

theorem coefficient_zero : coefficientFrobenius I L p 0=1 := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  ext i j
  change g.val i j^(p^0)=g.val i j
  rw [pow_zero,pow_one]

theorem coefficient_add (m n : ℕ) :
    coefficientFrobenius I L p (m+n)=coefficientFrobenius I L p m*coefficientFrobenius I L p n := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  ext i j
  change g.val i j^(p^(m+n))=(g.val i j^(p^n))^(p^m)
  rw [←pow_mul,pow_add,Nat.mul_comm (p^m) (p^n)]

theorem coefficient_power (k r : ℕ) :
    (coefficientFrobenius I L p k)^r=coefficientFrobenius I L p (k*r) := by
  induction r with
  | zero => rw [pow_zero,Nat.mul_zero,coefficient_zero]
  | succ r ih => rw [pow_succ,ih,Nat.mul_succ,coefficient_add]

theorem prime_power (k : ℕ) :
    (coefficientFrobenius I L p 1)^k=coefficientFrobenius I L p k := by
  simpa only [one_mul] using coefficient_power I L p 1 k

omit [IsAlgClosed L] [Fact p.Prime] [CharP L p] in
 theorem graph_square : (inverseTranspose (I:=I) (K:=L))^2=1 := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem graph_commute (k : ℕ) :
    Commute (inverseTranspose (I:=I) (K:=L)) (coefficientFrobenius I L p k) := by
  apply MulEquiv.ext
  intro g
  apply Units.ext
  rfl

theorem graph_coefficient_value (k : ℕ) (g : (Matrix I I L)ˣ) (i j : I) :
    (((inverseTranspose (I:=I) (K:=L))*coefficientFrobenius I L p k) g).val i j =
      g.inv j i^(p^k) := rfl

end Feit.MatrixPrimeFrobeniusR6