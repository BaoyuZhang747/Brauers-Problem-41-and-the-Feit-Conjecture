import Feit.CorrectedAutomorphismNormR6
import Feit.MatrixFrobeniusScalarTorusR6

/-! Exact corrected root powers on the full regular matrix group, including
its literal scalar torus. The ordered defect is retained; no membership in a
Levi, Lang solution or connected norm adjustment is inferred. -/
noncomputable section
namespace Feit.CorrectedMatrixFrobeniusPowerR6
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open MatrixFrobeniusScalarTorusR6 CorrectedAutomorphismNormR6
open Matrix
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem linear_power (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) :
    (MulAut.conj y*linearRoot I L p d k)^r=
      MulAut.conj (orderedNorm (linearRoot I L p d k) y r)*coefficientFrobenius I L p f :=
  corrected_power_root _ _ r (linearRoot_power I L p d k r f he hkr) y

theorem unitary_power (k r f : ℕ) (hr : Odd r) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) :
    (MulAut.conj y*unitaryRoot I L p k)^r=
      MulAut.conj (orderedNorm (unitaryRoot I L p k) y r)*unitaryRoot I L p f :=
  corrected_power_root _ _ r (unitaryRoot_power I L p k r f hr hkr) y

theorem linear_defect_fixed (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) (hy : coefficientFrobenius I L p f y=y) :
    coefficientFrobenius I L p f (orderedNorm (linearRoot I L p d k) y r)=
      orderedNorm (linearRoot I L p d k) y r :=
  root_norm_fixed _ _ r (linearRoot_power I L p d k r f he hkr) y hy

theorem unitary_defect_fixed (k r f : ℕ) (hr : Odd r) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) (hy : unitaryRoot I L p f y=y) :
    unitaryRoot I L p f (orderedNorm (unitaryRoot I L p k) y r)=
      orderedNorm (unitaryRoot I L p k) y r :=
  root_norm_fixed _ _ r (unitaryRoot_power I L p k r f hr hkr) y hy

theorem linear_power_scalar (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) (u : Lˣ) :
    (((MulAut.conj y*linearRoot I L p d k)^r) (GeneralLinearGroup.scalar I u))=
      GeneralLinearGroup.scalar I (u^(p^f)) := by
  have hp := congrArg (fun a : MulAut (Matrix I I L)ˣ => a (GeneralLinearGroup.scalar I u))
    (linear_power I L p d k r f he hkr y)
  exact hp.trans (by
    change MulAut.conj (orderedNorm (linearRoot I L p d k) y r)
      (coefficientFrobenius I L p f (GeneralLinearGroup.scalar I u))=_
    rw [prime_scalar,conjugation_scalar])

theorem unitary_power_scalar (k r f : ℕ) (hr : Odd r) (hkr : k*r=f)
    (y : (Matrix I I L)ˣ) (u : Lˣ) :
    (((MulAut.conj y*unitaryRoot I L p k)^r) (GeneralLinearGroup.scalar I u))=
      GeneralLinearGroup.scalar I ((u⁻¹)^(p^f)) := by
  have hp := congrArg (fun a : MulAut (Matrix I I L)ˣ => a (GeneralLinearGroup.scalar I u))
    (unitary_power I L p k r f hr hkr y)
  exact hp.trans (by
    change MulAut.conj (orderedNorm (unitaryRoot I L p k) y r)
      (unitaryRoot I L p f (GeneralLinearGroup.scalar I u))=_
    rw [unitaryRoot_scalar,conjugation_scalar])

theorem linear_adjusted_defect (d k r f : ℕ) (he : Even (d*r)) (hkr : k*r=f)
    (y t : (Matrix I I L)ˣ) :
    orderedNorm (linearRoot I L p d k) (t*y*(linearRoot I L p d k t)⁻¹) r=
      t*orderedNorm (linearRoot I L p d k) y r*(coefficientFrobenius I L p f t)⁻¹ :=
  norm_coboundary_root _ _ r (linearRoot_power I L p d k r f he hkr) y t

theorem unitary_adjusted_defect (k r f : ℕ) (hr : Odd r) (hkr : k*r=f)
    (y t : (Matrix I I L)ˣ) :
    orderedNorm (unitaryRoot I L p k) (t*y*(unitaryRoot I L p k t)⁻¹) r=
      t*orderedNorm (unitaryRoot I L p k) y r*(unitaryRoot I L p f t)⁻¹ :=
  norm_coboundary_root _ _ r (unitaryRoot_power I L p k r f hr hkr) y t

end Feit.CorrectedMatrixFrobeniusPowerR6
