import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Commute.Defs

/-! The literal pair-function calculation in `exc:g2-gallery-power`.
The same F, gamma and F3 act throughout. This module supplies no gallery,
cohomological or normalized scalar-period input. -/
namespace Feit.G2CoxeterGalleryPairPowerR29

variable {B : Type*}

/-- Simultaneous application of a point endomorphism to both gallery entries. -/
def diagonal : Function.End B →* Function.End (B × B) where
  toFun f z := (f z.1, f z.2)
  map_one' := by
    funext z
    rcases z with ⟨x, y⟩
    rfl
  map_mul' _ _ := rfl

/-- The manuscript operator `T(B0,B1) = (gamma(B1), F(gamma(B0)))`. -/
def pairOperator (F gamma : Function.End B) : Function.End (B × B) :=
  fun z => (gamma z.2, F (gamma z.1))

/-- The square is diagonal `F F3`, on the identical point carrier. -/
theorem pairOperator_sq (F gamma F3 : Function.End B)
    (hcomm : Commute F gamma) (hgamma : gamma ^ 2 = F3) :
    pairOperator F gamma ^ 2 = diagonal (F * F3) := by
  have hc (x : B) : gamma (F x) = F (gamma x) :=
    (congrFun hcomm.eq x).symm
  have hg (x : B) : gamma (gamma x) = F3 x := by
    have h := congrFun hgamma x
    change gamma (gamma x) = F3 x at h
    exact h
  funext z
  rcases z with ⟨x, y⟩
  change (gamma (F (gamma x)), F (gamma (gamma y))) =
    (F (F3 x), F (F3 y))
  simp only [hc, hg]

/-- From the same `F3^f = F`, the `2f`th power is diagonal `F^(f+1)`.
No geometric preservation or cohomological power is assumed. -/
theorem pairOperator_pow_two_mul (F gamma F3 : Function.End B)
    (hcomm : Commute F gamma) (hgamma : gamma ^ 2 = F3)
    (f : ℕ) (hpower : F3 ^ f = F) :
    pairOperator F gamma ^ (2 * f) = diagonal (F ^ (f + 1)) := by
  have hF3 : Commute F F3 := by
    rw [← hgamma]
    exact hcomm.pow_right 2
  calc
    pairOperator F gamma ^ (2 * f) = (pairOperator F gamma ^ 2) ^ f :=
      pow_mul _ 2 f
    _ = (diagonal (F * F3)) ^ f :=
      congrArg (fun z : Function.End (B × B) => z ^ f)
        (pairOperator_sq F gamma F3 hcomm hgamma)
    _ = diagonal ((F * F3) ^ f) :=
      (map_pow (diagonal (B := B)) (F * F3) f).symm
    _ = diagonal (F ^ f * F3 ^ f) :=
      congrArg (diagonal (B := B)) (hF3.mul_pow f)
    _ = diagonal (F ^ (f + 1)) := by rw [hpower, pow_succ]

end Feit.G2CoxeterGalleryPairPowerR29
