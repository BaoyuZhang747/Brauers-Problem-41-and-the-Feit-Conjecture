import Feit.FiniteModelFixedActionR12
import Feit.GroupSchemeNormTransportR12

/-! The actual subgroup morphism restricts to the actual fixed groups.
Inner correction by the SAME subgroup point preserves its scheme square,
and the derived fixed automorphisms are equivariant for this inclusion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.FiniteModelFixedInclusionR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open FiniteModelFixedActionR12

variable (k : Type) [Field k]
variable {H G : Grp (Over (Spec (CommRingCat.of k)))}

def fixedMap (i : H ⟶ G) (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F) :
    fixedPoints k FH →* fixedPoints k F where
  toFun x := ⟨pointMap k i x.val, by
    change pointEnd k F (pointMap k i x.val) = pointMap k i x.val
    exact (point_intertwines k i FH F hF x.val).symm.trans
      (congrArg (pointMap k i) x.property)⟩
  map_one' := Subtype.ext (map_one (pointMap k i))
  map_mul' x y := Subtype.ext (map_mul (pointMap k i) x.val y.val)

@[simp] theorem fixedMap_val (i : H ⟶ G) (FH : End H) (F : End G)
    (hF : FH ≫ i = i ≫ F) (x : fixedPoints k FH) :
    (fixedMap k i FH F hF x).val = pointMap k i x.val := rfl

theorem fixedMap_injective (i : H ⟶ G) [Mono i.hom.hom]
    (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F) :
    Function.Injective (fixedMap k i FH F hF) := by
  intro x y h
  apply Subtype.ext
  exact (cancel_mono i.hom.hom).mp (congrArg Subtype.val h)

theorem corrected_intertwines (i : H ⟶ G) (tauH : End H) (tau : End G)
    (hi : tauH ≫ i = i ≫ tau) (b : base k ⟶ H.X) :
    (innerEnd k H b * tauH) ≫ i =
      i ≫ (innerEnd k G (pointMap k i b) * tau) := by
  change (tauH ≫ (innerHom k H b).hom) ≫ i =
    i ≫ (tau ≫ (innerHom k G (pointMap k i b)).hom)
  rw [Category.assoc, inner_natural, ← Category.assoc, hi, Category.assoc]
  rfl

theorem fixedMap_equivariant
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (i : H ⟶ G) (FH : End H) (F : End G) (hF : FH ≫ i = i ≫ F)
    (tauH : End H) (tau : End G) (hi : tauH ≫ i = i ≫ tau)
    (hcH : Commute FH tauH) (hcG : Commute F tau)
    (hDH : FiniteModelSteinbergR11.Domain K k H tauH)
    (hDG : FiniteModelSteinbergR11.Domain K k G tau)
    (x : fixedPoints k FH) :
    fixedMap k i FH F hF (fixedAut k H K tauH FH hcH hDH x) =
      fixedAut k G K tau F hcG hDG (fixedMap k i FH F hF x) := by
  apply Subtype.ext
  exact point_intertwines k i tauH tau hi x.val

end Feit.FiniteModelFixedInclusionR12
