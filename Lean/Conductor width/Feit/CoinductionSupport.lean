import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual supported vectors and normal evaluations in coinduction

The inducing module embeds as functions supported on its subgroup. Evaluation
at an ambient element intertwines normal actions with the corresponding
conjugate. This is a module-theoretic support calculation in any characteristic.
-/

noncomputable section
namespace Feit.CoinductionSupport

attribute [local instance] Classical.propDecidable

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (H : Subgroup G) (X : Representation K H V) (Y : Representation K H W)

/-- The actual inducing module as equivariant functions supported on its subgroup. -/
def supportedUnit : Representation.IntertwiningMap X
    ((Representation.coind H.subtype X).comp H.subtype) where
  toLinearMap := (Rep.indToCoindAux (Rep.of X) 1).codRestrict _ fun v h x =>
    Rep.indToCoindAux_mul_snd 1 x v h
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change Rep.indToCoindAux (Rep.of X) 1 (X h v) x =
      Rep.indToCoindAux (Rep.of X) 1 v (x * (h : G))
    calc
      _ = Rep.indToCoindAux (Rep.of X) (h : G) (X h v) (x * (h : G)) := by
        simpa only [mul_inv_cancel] using
          Rep.indToCoindAux_fst_mul_inv (A := Rep.of X) (h : G) (h : G) x (X h v)
      _ = _ := by
        simpa only [mul_one] using
          Rep.indToCoindAux_mul_fst (A := Rep.of X) 1 (x * (h : G)) v h

@[simp] theorem supportedUnit_one (v : V) : (supportedUnit H X v).val 1 = v :=
  Rep.indToCoindAux_self (A := Rep.of X) (1 : G) v

theorem supportedUnit_injective : Function.Injective (supportedUnit H X) := by
  intro v w h
  simpa only [supportedUnit_one] using congrArg (fun f => f.val 1) h

/-- Evaluation at one is the genuine subgroup intertwiner. -/
def evaluateOne (A : Representation.IntertwiningMap X
    ((Representation.coind H.subtype Y).comp H.subtype)) :
    Representation.IntertwiningMap X Y where
  toLinearMap := (LinearMap.proj 1).comp
    ((Representation.coindV H.subtype Y).subtype.comp A.toLinearMap)
  isIntertwining' h := by
    apply LinearMap.ext
    intro v
    change (A (X h v)).val 1 = Y h ((A v).val 1)
    rw [A.isIntertwining]
    change (A v).val (1 * (h : G)) = Y h ((A v).val 1)
    change (A v).val (1 * H.subtype h) = Y h ((A v).val 1)
    simpa only [one_mul, mul_one] using (A v).property h 1

variable (N : Subgroup G) [N.Normal] (hNH : N ≤ H)

/-- The actual conjugated normal inclusion. -/
def conjugateInclusion (x : G) : N →* H :=
  (Subgroup.inclusion hNH).comp (MulAut.conjNormal x).toMonoidHom

/-- Evaluation at `x` sees the actual conjugate normal module. -/
def evaluateNormal (A : Representation.IntertwiningMap X
    ((Representation.coind H.subtype Y).comp H.subtype)) (x : G) :
    Representation.IntertwiningMap (X.comp (Subgroup.inclusion hNH))
      (Y.comp (conjugateInclusion H N hNH x)) where
  toLinearMap := (LinearMap.proj x).comp
    ((Representation.coindV H.subtype Y).subtype.comp A.toLinearMap)
  isIntertwining' n := by
    apply LinearMap.ext
    intro v
    change (A (X (Subgroup.inclusion hNH n) v)).val x =
      Y (conjugateInclusion H N hNH x n) ((A v).val x)
    rw [A.isIntertwining]
    change (A v).val (x * (n : G)) =
      Y (conjugateInclusion H N hNH x n) ((A v).val x)
    have hh := (A v).property (conjugateInclusion H N hNH x n) x
    change (A v).val ((x * (n : G) * x⁻¹) * x) = _ at hh
    simpa only [inv_mul_cancel_right] using hh

end Feit.CoinductionSupport
