import Feit.E6O7AlgebraicSeriesPairR45
import Feit.ClosedGroupSchemeFactorR8
import Feit.FiniteModelFixedInclusionR12

/-! The LOWER action for the actual algebraic Levi stabilizer.
The positive representative factors through the closed schematic image by
the retained closed-group factor theorem. Monic cancellation derives its
Frobenius square. Restriction to the literal fixed group is equivariant for
the supplied ORIGINAL upper fixed-group action. Its inverse and group laws
then follow from that action and the injective original Levi inclusion.
Thus no lower action, lower inverse, finite-point density, or inverse
scheme Frobenius is an input. The same actual image/representative model
and upper point-action dictionary remain precise source interpretations.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7OriginalLowerActionR45
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open E6O7AlgebraicSeriesPairR45

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {A X : Type} [Group A] [MulAction A X]
  (D : LeviImages k G (X := X)) (x : X)
  (representative : A → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
local notation "H" => MulAction.stabilizer A x

include himage in
theorem image_le (a : H) : (D.inclusion x).hom.hom.left.ker ≤
    ((D.inclusion x) ≫ representative a.val).hom.hom.left.ker := by
  have ha : a.val • x = x := a.property
  have he := himage a.val x
  rw [ha] at he
  exact he.le

def restriction (a : H) : End (D.group x) :=
  ClosedGroupSchemeFactorR8.lift k (D.inclusion x) ((D.inclusion x) ≫ representative a.val) (D.closed x)
    (image_le k G D x representative himage a)

theorem restriction_square (a : H) :
    restriction k G D x representative himage a ≫ (D.inclusion x) = (D.inclusion x) ≫ representative a.val :=
  ClosedGroupSchemeFactorR8.lift_fac k (D.inclusion x) ((D.inclusion x) ≫ representative a.val) (D.closed x)
    (image_le k G D x representative himage a)

variable [Mono (D.inclusion x).hom.hom]
  (F : End G) (FL : End (D.group x)) (hFL : FL ≫ (D.inclusion x) = (D.inclusion x) ≫ F)
  (hcomm : ∀ a, representative a ≫ F = F ≫ representative a)
  (upperAction : A →* MulAut (fixedPoints k F))
  (hupper : ∀ a n, (upperAction a n).val = pointEnd k (representative a) n.val)

local instance inclusion_mono : Mono (D.inclusion x) := by
  constructor
  intro Z f g he
  apply Grp.hom_ext
  apply (cancel_mono (D.inclusion x).hom.hom).mp
  exact congrArg (fun u : Z ⟶ G => u.hom.hom) he

include hFL hcomm in
theorem restriction_commutes (a : H) :
    FL ≫ restriction k G D x representative himage a =
      restriction k G D x representative himage a ≫ FL := by
  apply (cancel_mono (D.inclusion x)).mp
  rw [Category.assoc, restriction_square, ← Category.assoc, hFL,
    Category.assoc, ← hcomm, ← Category.assoc, ← restriction_square,
    Category.assoc, ← hFL, ← Category.assoc]

def lowerMap (a : H) : fixedPoints k FL →* fixedPoints k FL :=
  fixedMap k (restriction k G D x representative himage a) FL FL
    (restriction_commutes k G D x representative himage F FL hFL hcomm a)

include hupper in
theorem lower_equivariant (a : H) (m : fixedPoints k FL) :
    fixedMap k (D.inclusion x) FL F hFL (lowerMap k G D x representative himage F FL hFL hcomm a m) =
      upperAction a.val (fixedMap k (D.inclusion x) FL F hFL m) := by
  apply Subtype.ext
  change pointMap k (D.inclusion x) (pointEnd k (restriction k G D x representative himage a) m.val) = _
  rw [hupper]
  exact point_intertwines k (D.inclusion x) _ _ (restriction_square k G D x representative himage a) m.val

def lowerAut (a : H) : MulAut (fixedPoints k FL) where
  toFun := lowerMap k G D x representative himage F FL hFL hcomm a
  invFun := lowerMap k G D x representative himage F FL hFL hcomm a⁻¹
  left_inv m := by
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    rw [lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper,
      lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper]
    change upperAction (a.val⁻¹) (upperAction a.val _) = _
    rw [map_inv, MulAut.inv_apply_self]
  right_inv m := by
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    rw [lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper,
      lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper]
    change upperAction a.val (upperAction (a.val⁻¹) _) = _
    rw [map_inv, MulAut.apply_inv_self]
  map_mul' := (lowerMap k G D x representative himage F FL hFL hcomm a).map_mul

def lowerAction : H →* MulAut (fixedPoints k FL) where
  toFun := lowerAut k G D x representative himage F FL hFL hcomm upperAction hupper
  map_one' := by
    apply MulEquiv.ext
    intro m
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    change fixedMap k (D.inclusion x) FL F hFL
      (lowerMap k G D x representative himage F FL hFL hcomm 1 m) = _
    rw [lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper]
    change upperAction 1 _ = _
    rw [map_one]
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro m
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    change fixedMap k (D.inclusion x) FL F hFL
      (lowerMap k G D x representative himage F FL hFL hcomm (a * b) m) =
      fixedMap k (D.inclusion x) FL F hFL (lowerMap k G D x representative himage F FL hFL hcomm a
        (lowerMap k G D x representative himage F FL hFL hcomm b m))
    rw [lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper,
      lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper,
      lower_equivariant k G D x representative himage F FL hFL hcomm upperAction hupper]
    change upperAction (a.val * b.val) _ = upperAction a.val (upperAction b.val _)
    rw [map_mul]
    rfl

theorem lowerAction_point (a : H) (m : fixedPoints k FL) :
    (lowerAction k G D x representative himage F FL hFL hcomm upperAction hupper a m).val =
      pointEnd k (restriction k G D x representative himage a) m.val := rfl

end Feit.E6O7OriginalLowerActionR45
