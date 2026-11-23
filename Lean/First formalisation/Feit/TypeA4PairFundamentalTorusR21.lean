import Feit.TypeA4PairCorootTorusR21

/-! Fundamental characters of the SAME original glued lattice, constructed
from its proved integral root basis. Their difference under an actual simple
reflection is the original coroot character. No torus membership is assumed. -/
noncomputable section
namespace Feit.TypeA4PairFundamentalTorusR21
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairCorootTorusR21

variable (k : Type*) [CommRing k]

def fundamentalPoint (i : Fin 8) (a : kˣ) : glued →+ Additive kˣ where
  toFun x := Additive.ofMul (a ^ rootBasis.repr x i)
  map_zero' := by simp
  map_add' x y := by
    change a ^ rootBasis.repr (x + y) i =
      a ^ rootBasis.repr x i * a ^ rootBasis.repr y i
    simp only [map_add, Finsupp.add_apply, zpow_add]

theorem fundamentalPoint_apply (i : Fin 8) (a : kˣ) (x : glued) :
    (fundamentalPoint k i a x).toMul = a ^ rootBasis.repr x i := rfl

theorem fundamentalPoint_basis (i j : Fin 8) (a : kˣ) :
    (fundamentalPoint k i a (rootBasis j)).toMul = if j = i then a else 1 := by
  by_cases h : j = i <;> simp [fundamentalPoint, rootBasis.repr_self_apply, h]

theorem fundamentalPoint_simple (i : Fin 8) (a : kˣ) :
    (fundamentalPoint k i a (basisRoot i).val).toMul = a := by
  change (fundamentalPoint k i a (rootBasis i)).toMul = a
  simp [fundamentalPoint_basis]

theorem fundamental_coordinate_reflection (i : Fin 8) (x : glued) :
    rootBasis.repr (simpleReflection i x) i =
      rootBasis.repr x i - pairingHom (rootBasis i) x := by
  rw [simpleReflection_apply, map_sub, map_zsmul]
  simp

theorem fundamentalPoint_reflection_difference (i : Fin 8) (a : kˣ) :
    fundamentalPoint k i a +
        (-fundamentalPoint k i a).comp (simpleReflection i).toLinearMap.toAddMonoidHom =
      corootPoint k (basisRoot i) a := by
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  change a ^ rootBasis.repr x i *
      (a ^ rootBasis.repr (simpleReflection i x) i)⁻¹ =
    a ^ pairingHom (rootBasis i) x
  rw [← zpow_sub, fundamental_coordinate_reflection]
  congr 1
  omega

end Feit.TypeA4PairFundamentalTorusR21
