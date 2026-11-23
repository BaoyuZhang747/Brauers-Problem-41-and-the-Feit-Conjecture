import Feit.ScalarNormalizedBaseChangeR29
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Submonoid.Basic

/-! A deduction on one fixed graded piece of the original F4 cohomology.
Geometry means the actual action, step gamma^b and Frobenius on X(w4) or X(w8).
The pullback below is supplied only on their generated finite geometric maps.
Its authentic graded-space interpretation is a separate source attachment.
No graded inhabitant, signed multiplicity, normalized period or return is assumed. -/
noncomputable section
namespace Feit.F4RationalGradedPullbackR31
open Feit.ModularCyclicExtension (scalarUnit)
open MulOpposite

variable {S B : Type*} [Group S] (psi : MulAut S) (m : ℕ)

/-- Point maps of the SAME original variety, before any normalization scalar. -/
structure Geometry where
  action : S →* Function.End B
  step : Function.End B
  frobenius : Function.End B
  step_power : step ^ m = frobenius
  step_covariance : ∀ g, step * action g = action (psi g) * step

variable {psi m} (D : Geometry (B := B) psi m)

/-- The geometric interpretation is restricted to these generated maps. -/
def admissible : Submonoid (Function.End B) :=
  Submonoid.closure (Set.range D.action ∪ {D.step, D.frobenius})

def admissibleAction : S →* admissible D where
  toFun g := ⟨D.action g, Submonoid.subset_closure (Or.inl ⟨g, rfl⟩)⟩
  map_one' := Subtype.ext (map_one D.action)
  map_mul' g h := Subtype.ext (map_mul D.action g h)

def admissibleStep : admissible D :=
  ⟨D.step, Submonoid.subset_closure (Or.inr (by simp))⟩

def admissibleFrobenius : admissible D :=
  ⟨D.frobenius, Submonoid.subset_closure (Or.inr (by simp))⟩

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  (P : (admissible D)ᵐᵒᵖ →* Module.End K W) (mu : Kˣ)

/-- The group action on the SAME piece uses inverse pullback. -/
def normal : Representation K S W where
  toFun g := P (op (admissibleAction D (g⁻¹)))
  map_one' := by rw [inv_one, map_one, op_one, map_one]
  map_mul' g h := by rw [mul_inv_rev, map_mul, op_mul, map_mul]

variable (hm : 0 < m)
  (hF : P (op (admissibleFrobenius D)) = (scalarUnit (V := W) mu).val)

include hF in
theorem forward_power : P (op (admissibleStep D)) ^ m = (scalarUnit mu).val := by
  have ht : admissibleStep D ^ m = admissibleFrobenius D := by
    apply Subtype.ext
    exact D.step_power
  calc
    _ = P (op (admissibleStep D ^ m)) := by rw [op_pow, map_pow]
    _ = P (op (admissibleFrobenius D)) := congrArg (fun a => P (op a)) ht
    _ = _ := hF

/-- Invertibility is derived from the positive power and nonzero eigenvalue. -/
def forwardUnit : (Module.End K W)ˣ :=
  Units.ofPow (scalarUnit mu) (P (op (admissibleStep D))) hm.ne'
    (forward_power D P mu hF)

theorem forwardUnit_val : (forwardUnit D P mu hm hF).val =
    P (op (admissibleStep D)) := rfl

def inverseOperator : (Module.End K W)ˣ := (forwardUnit D P mu hm hF)⁻¹

theorem inverseOperator_power : inverseOperator D P mu hm hF ^ m =
    scalarUnit mu⁻¹ := by
  have ht : forwardUnit D P mu hm hF ^ m = scalarUnit mu := by
    apply Units.ext
    exact forward_power D P mu hF
  change (forwardUnit D P mu hm hF)⁻¹ ^ m = _
  rw [inv_pow, ht, map_inv]

theorem inverseOperator_covariance (g : S) :
    (inverseOperator D P mu hm hF).val * normal D P g *
      (inverseOperator D P mu hm hF).inv = normal D P (psi g) := by
  have ht : admissibleStep D * admissibleAction D (g⁻¹) =
      admissibleAction D (psi (g⁻¹)) * admissibleStep D := by
    apply Subtype.ext
    exact D.step_covariance (g⁻¹)
  have he := congrArg (fun a => P (op a)) ht
  simp only [op_mul, map_mul, map_inv] at he
  change normal D P g * (forwardUnit D P mu hm hF).val =
    (forwardUnit D P mu hm hF).val * normal D P (psi g) at he
  change (forwardUnit D P mu hm hF).inv * normal D P g *
    (forwardUnit D P mu hm hF).val = _
  calc
    _ = (forwardUnit D P mu hm hF).inv *
        (normal D P g * (forwardUnit D P mu hm hF).val) := mul_assoc _ _ _
    _ = (forwardUnit D P mu hm hF).inv *
        ((forwardUnit D P mu hm hF).val * normal D P (psi g)) := congrArg _ he
    _ = _ := by rw [← mul_assoc, Units.inv_val, one_mul]

end Feit.F4RationalGradedPullbackR31
