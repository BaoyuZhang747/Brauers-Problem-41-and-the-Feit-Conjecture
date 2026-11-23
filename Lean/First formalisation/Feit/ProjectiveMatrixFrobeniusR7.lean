import Feit.CenterQuotientAutomorphisms
import Feit.WeightCentralizerFrobeniusPowerR6
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! Actual automorphism descent from GL to its whole-center quotient PGL.
The monomial coefficient/graph Frobenius is constructed, and its square on
EVERY GL lift is proved. No projective Frobenius is supplied as a parameter. -/

noncomputable section
namespace Feit.ProjectiveMatrixFrobeniusR7
open Matrix WeightCentralizerFrobeniusPowerR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def automorphismHom : MulAut (GeneralLinearGroup I L) →* MulAut (ProjGenLinGroup I L) :=
  CenterQuotientAutomorphisms.automorphismHom ProjGenLinGroup.mk
    ProjGenLinGroup.mk_surjective ProjGenLinGroup.ker_mk

theorem automorphismHom_mk (a : MulAut (GeneralLinearGroup I L)) (g : GeneralLinearGroup I L) :
    automorphismHom I L a (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (a g) :=
  CenterQuotientAutomorphisms.automorphismHom_projection _ _ _ a g

def action (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) : MulAut (ProjGenLinGroup I L) :=
  automorphismHom I L (ambient I L e b f)

theorem action_mk (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) (g : GeneralLinearGroup I L) :
    action I L e b f (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (ambient I L e b f g) :=
  automorphismHom_mk I L _ g

theorem action_pow_mk (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L) (m : ℕ)
    (g : GeneralLinearGroup I L) :
    ((action I L e b f)^m) (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (((ambient I L e b f)^m) g) := by
  change ((automorphismHom I L (ambient I L e b f))^m) _=_
  rw [←map_pow,automorphismHom_mk]

theorem action_unique (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (a : MulAut (ProjGenLinGroup I L))
    (ha : ∀g, a (ProjGenLinGroup.mk g)=ProjGenLinGroup.mk (ambient I L e b f g)) :
    a=action I L e b f := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  exact (ha g).trans (action_mk I L e b f g).symm

end Feit.ProjectiveMatrixFrobeniusR7
