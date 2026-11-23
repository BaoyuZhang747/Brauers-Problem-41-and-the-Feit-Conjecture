import Feit.MatrixGraphFrobeniusRootsR6

/-! Literal scalar-torus action on the full matrix group. Inner corrections
leave every scalar matrix fixed; graph and coefficient powers remain explicit. -/
noncomputable section
namespace Feit.MatrixFrobeniusScalarTorusR6
open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open Matrix
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

theorem conjugation_scalar (y : (Matrix I I L)ˣ) (u : Lˣ) :
    MulAut.conj y (GeneralLinearGroup.scalar I u)=GeneralLinearGroup.scalar I u := by
  change y*GeneralLinearGroup.scalar I u*y⁻¹=GeneralLinearGroup.scalar I u
  rw [←GeneralLinearGroup.scalar_commute u y,mul_assoc,mul_inv_cancel,mul_one]

theorem coefficients_scalar (sigma : L≃+*L) (u : Lˣ) :
    coefficients sigma (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I (Units.mapEquiv sigma.toMulEquiv u) := by
  apply Units.ext
  change (Matrix.scalar I u.val).map sigma=Matrix.scalar I (sigma u.val)
  ext i j
  by_cases h : i=j <;> simp [Matrix.scalar,Matrix.diagonal,h]

theorem graph_scalar (u : Lˣ) :
    inverseTranspose (GeneralLinearGroup.scalar I u)=GeneralLinearGroup.scalar I u⁻¹ := by
  apply Units.ext
  change (Matrix.scalar I u⁻¹.val).transpose=Matrix.scalar I u⁻¹.val
  exact Matrix.diagonal_transpose _

variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem prime_scalar (k : ℕ) (u : Lˣ) :
    coefficientFrobenius I L p k (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I (u^(p^k)) := by
  rw [coefficientFrobenius,coefficients_scalar]
  congr 1

theorem unitaryRoot_scalar (k : ℕ) (u : Lˣ) :
    unitaryRoot I L p k (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I ((u⁻¹)^(p^k)) := by
  change inverseTranspose (coefficientFrobenius I L p k (GeneralLinearGroup.scalar I u))=_
  rw [prime_scalar,graph_scalar,inv_pow]

theorem linearRoot_scalar (d k : ℕ) (hd : d≤1) (u : Lˣ) :
    linearRoot I L p d k (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I (if d=0 then u^(p^k) else (u⁻¹)^(p^k)) := by
  have hc : d=0 ∨ d=1 := by omega
  rcases hc with rfl | rfl
  · simpa only [linearRoot,pow_zero,one_mul,ite_true] using prime_scalar I L p k u
  · simpa only [linearRoot,pow_one,unitaryRoot,Nat.one_ne_zero,ite_false] using unitaryRoot_scalar I L p k u

theorem corrected_linear_scalar (d k : ℕ) (hd : d≤1) (y : (Matrix I I L)ˣ) (u : Lˣ) :
    (MulAut.conj y*linearRoot I L p d k) (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I (if d=0 then u^(p^k) else (u⁻¹)^(p^k)) := by
  change MulAut.conj y (linearRoot I L p d k (GeneralLinearGroup.scalar I u))=_
  rw [linearRoot_scalar I L p d k hd,conjugation_scalar]

theorem corrected_unitary_scalar (k : ℕ) (y : (Matrix I I L)ˣ) (u : Lˣ) :
    (MulAut.conj y*unitaryRoot I L p k) (GeneralLinearGroup.scalar I u)=
      GeneralLinearGroup.scalar I ((u⁻¹)^(p^k)) := by
  change MulAut.conj y (unitaryRoot I L p k (GeneralLinearGroup.scalar I u))=_
  rw [unitaryRoot_scalar,conjugation_scalar]

end Feit.MatrixFrobeniusScalarTorusR6
