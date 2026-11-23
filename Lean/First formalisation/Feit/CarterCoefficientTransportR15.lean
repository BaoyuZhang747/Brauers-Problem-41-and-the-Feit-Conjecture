import Feit.CarterCoefficientIntertwinerR15
import Feit.RadicalAverageTransportR14
import Feit.CoefficientTransportPowerR14

/-! Pure automorphism transport of the actual coefficient-times-theta map.
The radical, representative and coefficient map all move literally. This
does not identify the moved map with a chosen support-basis element, and it
does not assert conjugation by the additional averaged factor in D. -/
noncomputable section
namespace Feit.CarterCoefficientTransportR15
open CarterCoefficientIntertwinerR15 RadicalAverageTranslationR14
open RadicalAverageTransportR14 RadicalSemilinearReturnR13
open CoefficientTransportPowerR14

variable {K G V : Type*} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]
  (a : MulAut G) (A : (Module.End K V)ˣ)
  (U : Subgroup G) (n : G) (T : Module.End K V)

theorem transport_coefficientTheta :
    (transport a A.val).comp (coefficientTheta U n T) =
      (coefficientTheta (U.map a.toMonoidHom) (a n) (A.val * T * A.inv)).comp
        (transport a A.val) := by
  apply LinearMap.ext
  intro f
  funext x
  have hx := congrFun (LinearMap.congr_fun (transport_theta a A.val U n) f) x
  change A.val (theta (K := K) U n f (a.symm x)) =
    theta (K := K) (U.map a.toMonoidHom) (a n) (transport a A.val f) x at hx
  change A.val (T (theta (K := K) U n f (a.symm x))) =
    A.val (T (A.inv (theta (K := K) (U.map a.toMonoidHom) (a n)
      (transport a A.val f) x)))
  rw [← hx]
  have hi := LinearMap.congr_fun A.inv_val (theta (K := K) U n f (a.symm x))
  change A.inv (A.val (theta (K := K) U n f (a.symm x))) =
    theta (K := K) U n f (a.symm x) at hi
  rw [hi]

theorem conjugate_coefficientTheta :
    transport a A.val * coefficientTheta U n T * transport a⁻¹ A.inv =
      coefficientTheta (U.map a.toMonoidHom) (a n) (A.val * T * A.inv) := by
  have hc : transport a A.val * coefficientTheta U n T =
      coefficientTheta (U.map a.toMonoidHom) (a n) (A.val * T * A.inv) *
        transport a A.val := transport_coefficientTheta a A U n T
  rw [hc, mul_assoc, transport_mul, mul_inv_cancel, A.val_inv,
    transport_one, mul_one]

end Feit.CarterCoefficientTransportR15
