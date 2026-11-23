import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module

/-! The literal divided-quadratic rank-one word on specified module strings.
Multiplication of endomorphisms acts rightmost first. All conclusions follow
from the displayed vector actions, without division by two, independence of
the vectors, or a supplied Weyl/sign/group identification. -/
namespace Feit.DividedQuadraticStringActionR21

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  (E F D Dminus : Module.End k V)

def word : Module.End k V := (1 + E + D) * (1 - F + Dminus) * (1 + E + D)

theorem ordinary_string (vMinus vPlus : V)
    (hEm : E vMinus = vPlus) (hEp : E vPlus = 0)
    (hFp : F vPlus = vMinus) (hFm : F vMinus = 0)
    (hDm : D vMinus = 0) (hDp : D vPlus = 0)
    (hDmm : Dminus vMinus = 0) (hDmp : Dminus vPlus = 0) :
    word E F D Dminus vMinus = vPlus ∧
      word E F D Dminus vPlus = -vMinus := by
  constructor <;>
    simp only [word, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_add, map_sub, map_smul, map_zero,
      hEm, hEp, hFp, hFm, hDm, hDp, hDmm, hDmp] <;>
    module

theorem exceptional_string (uMinus h uPlus : V)
    (hEm : E uMinus = h) (hEh : E h = (2 : k) • uPlus) (hEp : E uPlus = 0)
    (hDm : D uMinus = uPlus) (hDh : D h = 0) (hDp : D uPlus = 0)
    (hFp : F uPlus = h) (hFh : F h = (2 : k) • uMinus) (hFm : F uMinus = 0)
    (hDmp : Dminus uPlus = uMinus) (hDmh : Dminus h = 0)
    (hDmm : Dminus uMinus = 0) :
    word E F D Dminus uMinus = uPlus ∧
      word E F D Dminus h = -h ∧ word E F D Dminus uPlus = uMinus := by
  constructor
  · simp only [word, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_add, map_sub, map_smul, map_zero,
      hEm, hEh, hEp, hDm, hDh, hDp, hFp, hFh, hFm, hDmp, hDmh, hDmm]
    module
  · constructor <;>
      simp only [word, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Module.End.one_apply, map_add, map_sub, map_smul, map_zero,
        hEm, hEh, hEp, hDm, hDh, hDp, hFp, hFh, hFm, hDmp, hDmh, hDmm] <;>
      module

theorem zero_string (v : V) (hE : E v = 0) (hF : F v = 0)
    (hD : D v = 0) (hDm : Dminus v = 0) : word E F D Dminus v = v := by
  simp only [word, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_add, map_sub, map_zero, hE, hF, hD, hDm]
  module

theorem cartan_vector (uMinus h uPlus z : V) (c : k)
    (hEm : E uMinus = h) (hEh : E h = (2 : k) • uPlus) (hEp : E uPlus = 0)
    (hDm : D uMinus = uPlus) (hDh : D h = 0) (hDp : D uPlus = 0)
    (hFp : F uPlus = h) (hFh : F h = (2 : k) • uMinus) (hFm : F uMinus = 0)
    (hDmp : Dminus uPlus = uMinus) (hDmh : Dminus h = 0)
    (hDmm : Dminus uMinus = 0)
    (hEz : E z = c • uPlus) (hFz : F z = c • uMinus)
    (hDz : D z = 0) (hDmz : Dminus z = 0) :
    word E F D Dminus z = z - c • h := by
  simp only [word, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_add, map_sub, map_smul, map_zero,
    hEz, hFz, hDz, hDmz,
    hEm, hEh, hEp, hDm, hDh, hDp, hFp, hFh, hFm, hDmp, hDmh, hDmm]
  module

end Feit.DividedQuadraticStringActionR21
