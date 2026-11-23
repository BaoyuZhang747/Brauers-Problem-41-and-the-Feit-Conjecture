import Feit.SimpleClassAutomorphisms
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Actual restriction from an ambient representation supplies its conjugation
equivalences. In particular a chosen extension supplies the normal invariance
used by the detector, without a separate invariance input. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K A V W : Type u} [Field K] [Group A]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def restrictionPullEquiv (N : Subgroup A) [N.Normal]
    (R : Representation K A V) (g : A) :
    Equiv (pull (MulAut.conjNormal g) (R.comp N.subtype)) (R.comp N.subtype) where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv (R.asGroupHom g)
  isIntertwining' n := by
    ext v
    change R g (R ((MulAut.conjNormal g).symm n : A) v) = R n (R g v)
    rw [MulAut.conjNormal_symm_apply]
    change (R g * R (g⁻¹ * (n : A) * g)) v = (R n * R g) v
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]

/-- An arbitrary equivalent model of the normal restriction inherits the
constructed equivalences, so the normal representation need not be definitional. -/
def restrictionModelPullEquiv (N : Subgroup A) [N.Normal]
    (R : Representation K A V) (ρ : Representation K N W)
    (e : Equiv (R.comp N.subtype) ρ) (g : A) :
    Equiv (pull (MulAut.conjNormal g) ρ) ρ :=
  (pullEquiv (MulAut.conjNormal g) e.symm).trans ((restrictionPullEquiv N R g).trans e)

end Feit.SimpleRepresentationClasses
