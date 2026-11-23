import Feit.IdempotentEndomorphismCornerR2
import Mathlib.Algebra.Ring.Subring.Basic

/-! Restriction of operators commuting with an actual idempotent is a
unital ring homomorphism on the actual centralizer. Thus its products and
powers are inherited as equalities of actual restricted operators. -/

noncomputable section
namespace Feit.IdempotentRangeRestrictionR2

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (e : Module.End R M)

abbrev commutingOperators := Subring.centralizer ({e} : Set (Module.End R M))

theorem commute_eq (f : commutingOperators e) : e * f.val = f.val * e :=
  f.property e (Set.mem_singleton e)

/-- Literal restriction, defined because the operator commutes with e. -/
def restrict (f : commutingOperators e) : Module.End R (LinearMap.range e) where
  toFun x := ⟨f.val x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨f.val y, ?_⟩
    rw [← hy]
    exact LinearMap.congr_fun (commute_eq e f) y⟩
  map_add' x y := Subtype.ext (map_add f.val x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f.val r x.val)

@[simp] theorem restrict_apply (f : commutingOperators e) (x : LinearMap.range e) :
    (restrict e f x).val = f.val x.val := rfl

/-- Every ring relation, including multiplication and power relations,
passes to the actual invariant range. -/
def restrictionHom : commutingOperators e →+* Module.End R (LinearMap.range e) where
  toFun := restrict e
  map_one' := by ext x; rfl
  map_mul' f g := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' f g := by ext x; rfl

theorem restrict_mul (f g : commutingOperators e) :
    restrict e (f * g) = restrict e f * restrict e g :=
  (restrictionHom e).map_mul f g

theorem restrict_pow (f : commutingOperators e) (n : ℕ) :
    restrict e (f ^ n) = (restrict e f) ^ n :=
  map_pow (restrictionHom e) f n

theorem power_relation (f g : commutingOperators e) (n : ℕ)
    (h : f.val ^ n = g.val) : (restrict e f) ^ n = restrict e g := by
  rw [← restrict_pow]
  exact congrArg (restrict e) (Subtype.ext h)

theorem multiplication_relation (f g h : commutingOperators e)
    (heq : f.val * g.val = h.val) : restrict e f * restrict e g = restrict e h := by
  rw [← restrict_mul]
  exact congrArg (restrict e) (Subtype.ext heq)

variable (he : IsIdempotentElem e)

include he in
/-- This actual restriction corresponds to the compressed operator e*f*e
under the already proved range/corner equivalence. -/
theorem extend_restrict (f : commutingOperators e) :
    IdempotentEndomorphismCornerR2.extend e (restrict e f) = e * f.val * e := by
  ext x
  change f.val (e x) = e (f.val (e x))
  have h := LinearMap.congr_fun (commute_eq e f) (e x)
  change e (f.val (e x)) = f.val (e (e x)) at h
  rw [IdempotentEndomorphismCornerR2.apply_apply e he] at h
  exact h.symm

end Feit.IdempotentRangeRestrictionR2
