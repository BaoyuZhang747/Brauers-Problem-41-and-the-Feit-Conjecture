import Feit.GroupSchemeInnerEndR12
import Feit.GroupSchemePointEndPowerR11
import Feit.CenterFreeEndomorphismRationalityR12

/-! Rationality of an actual scheme inner correction, from its actual
commutation square. Point surjectivity and trivial point centre remain
explicit geometric recognition obligations. No point equality is promoted
to a scheme equality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeCorrectionRationalityR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemePointEndPowerR11

variable (k : Type) [Field k]
variable (G : Grp (Over (Spec (CommRingCat.of k))))

theorem point_commute (F f : End G) (h : Commute F f) :
    Function.Commute (pointEnd k F) (pointEnd k f) := by
  have hh := congrArg (pointEndHom k) h.eq
  rw [map_mul, map_mul] at hh
  intro x
  exact congrArg (fun e : Monoid.End (base k ⟶ G.X) => e x) hh

theorem inner_corrected_apply (f : End G) (z x : base k ⟶ G.X) :
    pointEnd k (innerEnd k G z * f) x = z * pointEnd k f x * z⁻¹ := by
  have hh := congrArg (fun e : Monoid.End (base k ⟶ G.X) => e x)
    ((pointEndHom k).map_mul (innerEnd k G z) f)
  change pointEnd k (innerEnd k G z * f) x =
    pointEnd k (innerEnd k G z) (pointEnd k f x) at hh
  rw [innerEnd_point] at hh
  exact hh

theorem fixed_of_corrected_commute (F f : End G) (z : base k ⟶ G.X)
    (hcenter : Subgroup.center (base k ⟶ G.X) = ⊥)
    (hsurj : Function.Surjective ((pointEnd k F).comp (pointEnd k f)))
    (hcomm : Commute F f) (hcorrect : Commute F (innerEnd k G z * f)) :
    pointEnd k F z = z := by
  apply CenterFreeEndomorphismRationalityR12.fixed_of_corrected_commute
    (pointEnd k F) (pointEnd k f) z hcenter hsurj (point_commute k G F f hcomm)
  intro x
  simpa only [inner_corrected_apply] using
    (point_commute k G F (innerEnd k G z * f) hcorrect x)

end Feit.GroupSchemeCorrectionRationalityR12
