import Feit.RepresentationHomBaseChangeR2
import Mathlib.Algebra.Algebra.Equiv

/-! Conjugation of self-intertwiners through the given representation
equivalence. The algebra equivalence uses the SAME existing homCongr map. -/
noncomputable section
open Representation
open Feit.RepresentationHomBaseChangeR2

namespace Feit.RepresentationEndCongrR18

variable {k G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {rho : Representation k G V} {sigma : Representation k G W}
  (e : Representation.Equiv rho sigma)

theorem homCongr_one :
    homCongr e e (1 : IntertwiningMap rho rho) = 1 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change e (e.symm v) = v
  exact Representation.Equiv.apply_symm_apply e v

theorem homCongr_mul (T S : IntertwiningMap rho rho) :
    homCongr e e (T * S) = homCongr e e T * homCongr e e S := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change e (T (S (e.symm v))) =
    e (T (e.symm (e (S (e.symm v)))))
  rw [Representation.Equiv.symm_apply_apply]

/-- Conjugation on the full self-intertwiner algebra by the given equivalence. -/
def endCongr : IntertwiningMap rho rho ≃ₐ[k] IntertwiningMap sigma sigma :=
  AlgEquiv.ofLinearEquiv (homCongr e e) (homCongr_one e) (homCongr_mul e)

theorem endCongr_toLinearEquiv : (endCongr e).toLinearEquiv = homCongr e e := rfl

theorem endCongr_apply (T : IntertwiningMap rho rho) (v : W) :
    endCongr e T v = e (T (e.symm v)) := rfl

end Feit.RepresentationEndCongrR18
