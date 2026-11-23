import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Idempotents

/-! The literal endomorphism ring of the range of an actual idempotent is
the literal corner e End(M) e. Extension is inclusion followed by the range
endomorphism and the actual projection; restriction is its inverse.
Neither primitivity nor irreducibility nor semisimplicity is assumed.
-/

noncomputable section
namespace Feit.IdempotentEndomorphismCornerR2

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (e : Module.End R M) (he : IsIdempotentElem e)

include he in
theorem apply_apply (x : M) : e (e x) = e x := LinearMap.congr_fun he.eq x

include he in
theorem apply_range (x : LinearMap.range e) : e x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, apply_apply e he]

/-- Extend an actual endomorphism of the range by the idempotent projection. -/
def extend (f : Module.End R (LinearMap.range e)) : Module.End R M :=
  (LinearMap.range e).subtype.comp (f.comp e.rangeRestrict)

@[simp] theorem extend_apply (f : Module.End R (LinearMap.range e)) (x : M) :
    extend e f x = (f (e.rangeRestrict x)).val := rfl

include he in
theorem mul_extend (f : Module.End R (LinearMap.range e)) : e * extend e f = extend e f := by
  ext x
  exact apply_range e he (f (e.rangeRestrict x))

include he in
theorem extend_mul (f : Module.End R (LinearMap.range e)) : extend e f * e = extend e f := by
  ext x
  change (f (e.rangeRestrict (e x))).val = (f (e.rangeRestrict x)).val
  congr 2
  exact Subtype.ext (apply_apply e he x)

/-- The target is mathlib's concrete corner, whose unit is e. -/
def toCorner (f : Module.End R (LinearMap.range e)) : he.Corner :=
  ⟨extend e f, (Subsemigroup.mem_corner_iff he).mpr ⟨mul_extend e he f, extend_mul e he f⟩⟩

/-- Every element of the literal corner preserves the actual range. -/
def restrict (f : he.Corner) : Module.End R (LinearMap.range e) where
  toFun x := ⟨f.val x.val, f.val x.val,
    LinearMap.congr_fun ((Subsemigroup.mem_corner_iff he).mp f.property).1 x.val⟩
  map_add' x y := Subtype.ext (map_add f.val x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f.val r x.val)

@[simp] theorem restrict_apply (f : he.Corner) (x : LinearMap.range e) :
    (restrict e he f x).val = f.val x.val := rfl

/-- The actual range/corner equivalence, including addition and composition. -/
def ringEquiv : Module.End R (LinearMap.range e) ≃+* he.Corner where
  toFun := toCorner e he
  invFun := restrict e he
  left_inv f := by
    ext x
    change (f (e.rangeRestrict x.val)).val = (f x).val
    congr 2
    exact Subtype.ext (apply_range e he x)
  right_inv f := by
    apply Subtype.ext
    ext x
    exact LinearMap.congr_fun ((Subsemigroup.mem_corner_iff he).mp f.property).2 x
  map_mul' f g := by
    apply Subtype.ext
    ext x
    change (f (g (e.rangeRestrict x))).val =
      (f (e.rangeRestrict (g (e.rangeRestrict x)).val)).val
    congr 2
    exact (Subtype.ext (apply_range e he (g (e.rangeRestrict x)))).symm
  map_add' f g := by
    apply Subtype.ext
    ext x
    rfl

@[simp] theorem ringEquiv_apply (f : Module.End R (LinearMap.range e)) (x : M) :
    ((ringEquiv e he f).val) x = (f (e.rangeRestrict x)).val := rfl

@[simp] theorem ringEquiv_symm_apply (f : he.Corner) (x : LinearMap.range e) :
    ((ringEquiv e he).symm f x).val = f.val x.val := rfl

/-- The identity on the range extends to the original idempotent. -/
theorem extend_one : extend e (1 : Module.End R (LinearMap.range e)) = e := by
  ext x
  rfl

end Feit.IdempotentEndomorphismCornerR2
