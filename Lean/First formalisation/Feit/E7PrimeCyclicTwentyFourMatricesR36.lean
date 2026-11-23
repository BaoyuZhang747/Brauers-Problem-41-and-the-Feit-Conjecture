import Feit.FieldPrimeCyclicTwelveMatricesR32
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Literal prime-field matrices in lit:e7-cyclotomic-subgroup.
The original A1 x A5 subsystem embedding is a separate cited input.
All closed finite matrix computations below use kernel-reduced `decide`.
No assertion about the E7 embedding or its character is assumed here. -/
noncomputable section
namespace Feit.E7PrimeCyclicTwentyFourMatricesR36
open Matrix
open scoped MatrixGroups

local instance fieldRing : CommRing (ZMod 2) := (inferInstance : Field (ZMod 2)).toCommRing

def jordan : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0;
     0, 0, 1, 1, 0, 0;
     0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1]

def jordanSquare : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 1, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

def jordanFourth : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

theorem jordan_det : jordan.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (by decide : jordan.IsUpperTriangular)]
  decide

def eighth : SL(6, ZMod 2) := ⟨jordan, jordan_det⟩

theorem eighth_square :
    (((eighth ^ 2 : SL(6, ZMod 2))) : Matrix (Fin 6) (Fin 6) (ZMod 2)) =
      jordanSquare := by
  change jordan ^ 2 = jordanSquare
  rw [pow_two]
  decide

theorem eighth_fourth :
    (((eighth ^ 4 : SL(6, ZMod 2))) : Matrix (Fin 6) (Fin 6) (ZMod 2)) =
      jordanFourth := by
  rw [show 4 = 2 + 2 from rfl, pow_add, SpecialLinearGroup.coe_mul, eighth_square]
  decide

theorem eighth_pow_eight : eighth ^ 8 = 1 := by
  apply Subtype.ext
  change (((eighth ^ 8 : SL(6, ZMod 2))) : Matrix (Fin 6) (Fin 6) (ZMod 2)) = 1
  rw [show 8 = 4 + 4 from rfl, pow_add, SpecialLinearGroup.coe_mul, eighth_fourth]
  decide

theorem eighth_order : orderOf eighth = 8 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · intro h
    have he := congrArg (fun g : SL(6, ZMod 2) => g 0 4) h
    change ((eighth ^ 4 : SL(6, ZMod 2)) : Matrix (Fin 6) (Fin 6) (ZMod 2)) 0 4 = 0 at he
    rw [eighth_fourth] at he
    change (1 : ZMod 2) = 0 at he
    exact one_ne_zero he
  · exact eighth_pow_eight

theorem commuting_images_order_twenty_four {G : Type*} [Group G]
    (e3 : SL(2, ZMod 2) →* G) (e8 : SL(6, ZMod 2) →* G)
    (h3 : Function.Injective e3) (h8 : Function.Injective e8)
    (hcomm : ∀ a b, Commute (e3 a) (e8 b)) :
    orderOf (e3 (FieldPrimeCyclicTwelveMatricesR32.third (k := ZMod 2)) * e8 eighth) = 24 := by
  have ht : orderOf (e3 (FieldPrimeCyclicTwelveMatricesR32.third (k := ZMod 2))) = 3 :=
    (orderOf_injective e3 h3 (FieldPrimeCyclicTwelveMatricesR32.third (k := ZMod 2))).trans
      (FieldPrimeCyclicTwelveMatricesR32.third_order (k := ZMod 2))
  have hu : orderOf (e8 eighth) = 8 :=
    (orderOf_injective e8 h8 eighth).trans eighth_order
  rw [(hcomm (FieldPrimeCyclicTwelveMatricesR32.third (k := ZMod 2)) eighth).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rw [ht, hu]; decide), ht, hu]

end Feit.E7PrimeCyclicTwentyFourMatricesR36
