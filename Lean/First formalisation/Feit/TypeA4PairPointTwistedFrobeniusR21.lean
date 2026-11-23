import Feit.TypeA4PairPointFrobeniusR20
import Feit.TypeA4PairPointCancellationR20

/-! One power of the SAME positive lift cancels the actual field Frobenius on
the constructed order-five point. The same exponent supplies both the
units-valued point equation and its literal field-value equation. Identification
with the original finite E8 torus remains separate. -/
noncomputable section
namespace Feit.TypeA4PairPointTwistedFrobeniusR21
open TypeA4PairGlueLatticeR20 TypeA4PairPositiveLiftR20
open TypeA4PairOrderFivePointR20 TypeA4PairPointFrobeniusR20
open TypeA4PairPointCancellationR20

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
variable {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem exists_positiveLift_frobenius_fixed
    (hp : p % 5 = 2 ∨ p % 5 = 3) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧ ∀ x : glued,
      frobeniusPoint K p (point hζ) ((gluedPositiveLift.toEquiv ^ n) x) =
        point hζ x ∧
      frobenius K p ((point hζ ((gluedPositiveLift.toEquiv ^ n) x)).toMul : K) =
        ((point hζ x).toMul : K) := by
  obtain ⟨n, hn, h⟩ := exists_positiveLift_cancel hζ p hp
  have hfix (x : glued) :
      frobeniusPoint K p (point hζ) ((gluedPositiveLift.toEquiv ^ n) x) =
        point hζ x := by
    rw [frobeniusPoint_apply]
    exact h x
  refine ⟨n, hn, ?_⟩
  intro x
  refine ⟨hfix x, ?_⟩
  have hv := congrArg (fun y : Additive Kˣ => (y.toMul : K)) (hfix x)
  simpa only [frobeniusPoint_field_value] using hv

end Feit.TypeA4PairPointTwistedFrobeniusR21
