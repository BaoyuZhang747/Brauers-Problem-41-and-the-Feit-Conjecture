import Feit.LangNormCarrier
import Feit.GroupSchemeFixedPointActionR8

/-! Ordered norms and fixedness along the actual subgroup morphism.
No replacement of the prescribed norm witness is made, and fixedness is
reflected only through the stated injective point map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeNormTransportR12
open LangNormCarrier AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem twistedProduct_map {X Y : Type*} [Group X] [Group Y]
    (f : X →* X) (g : Y →* Y) (i : X →* Y)
    (hi : Function.Semiconj i f g) (b : X) (m : ℕ) :
    i (twistedProduct f b m) = twistedProduct g (i b) m := by
  induction m with
  | zero => exact i.map_one
  | succ m ih =>
    rw [twistedProduct, map_mul, ih, twistedProduct]
    exact congrArg (fun t => twistedProduct g (i b) m * t) (hi.iterate_right m b)

variable (k : Type) [Field k]
variable {H G : Grp (Over (Spec (CommRingCat.of k)))}

def pointMap (i : H ⟶ G) : (base k ⟶ H.X) →* (base k ⟶ G.X) where
  toFun x := x ≫ i.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' x y := MonObj.mul_comp x y _

theorem point_intertwines (i : H ⟶ G) (f : End H) (g : End G)
    (hi : f ≫ i = i ≫ g) :
    Function.Semiconj (pointMap k i) (pointEnd k f) (pointEnd k g) := by
  intro b
  have h := congrArg (fun t : H ⟶ G => b ≫ t.hom.hom) hi
  change b ≫ (f.hom.hom ≫ i.hom.hom) = b ≫ (i.hom.hom ≫ g.hom.hom) at h
  change (b ≫ f.hom.hom) ≫ i.hom.hom = (b ≫ i.hom.hom) ≫ g.hom.hom
  exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

theorem norm_map (i : H ⟶ G) (tauH : End H) (tau : End G)
    (hi : tauH ≫ i = i ≫ tau) (b : base k ⟶ H.X) (m : ℕ) :
    pointMap k i (twistedProduct (pointEnd k tauH) b m) =
      twistedProduct (pointEnd k tau) (pointMap k i b) m :=
  twistedProduct_map (pointEnd k tauH) (pointEnd k tau) (pointMap k i)
    (point_intertwines k i tauH tau hi) b m

theorem fixed_iff (i : H ⟶ G) (FH : End H) (F : End G)
    (hi : FH ≫ i = i ≫ F) (hinj : Function.Injective (pointMap k i))
    (b : base k ⟶ H.X) :
    pointEnd k F (pointMap k i b) = pointMap k i b ↔ pointEnd k FH b = b := by
  have h := point_intertwines k i FH F hi b
  constructor
  · intro hb
    apply hinj
    exact h.trans hb
  · intro hb
    exact h.symm.trans (congrArg (pointMap k i) hb)

end Feit.GroupSchemeNormTransportR12
