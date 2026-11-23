import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! Direct pullbacks in an over category. This is the concrete cospan
construction underlying Mathlib's more general connected-limit theorem in
CategoryTheory/Limits/Constructions/Over/Connected.lean (Johan Commelin,
Reid Barton, Bhavik Mehta, Apache 2.0). We only need pullbacks: the actual
base pullback, its literal structure map, and preservation by Over.forget.
The unrelated filtered/under-category dependency closure is not imported. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
namespace Feit.OverPullbacksR8
universe v u
variable {C : Type u} [Category.{v} C] (S : C)
  {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f.left g.left]

def object : Over S := Over.mk (pullback.fst f.left g.left ≫ X.hom)

def first : object S f g ⟶ X := Over.homMk (pullback.fst f.left g.left) rfl

def second : object S f g ⟶ Y := Over.homMk (pullback.snd f.left g.left) (by
  change pullback.snd f.left g.left ≫ Y.hom=pullback.fst f.left g.left ≫ X.hom
  rw [←g.w,←f.w,←Category.assoc,←Category.assoc,pullback.condition])

theorem condition : first S f g ≫ f=second S f g ≫ g := by
  apply Over.OverMorphism.ext
  exact pullback.condition

def cone : PullbackCone f g := PullbackCone.mk (first S f g) (second S f g) (condition S f g)

def lift (s : PullbackCone f g) : s.pt ⟶ object S f g :=
  Over.homMk (pullback.lift s.fst.left s.snd.left (congrArg (fun h=>h.left) s.condition)) (by
    change pullback.lift s.fst.left s.snd.left _ ≫ (pullback.fst f.left g.left ≫ X.hom)=s.pt.hom
    rw [←Category.assoc,pullback.lift_fst]
    exact s.fst.w)

def coneIsLimit : IsLimit (cone S f g) :=
  PullbackCone.IsLimit.mk (condition S f g) (lift S f g)
    (fun s=>by apply Over.OverMorphism.ext; exact pullback.lift_fst _ _ _)
    (fun s=>by apply Over.OverMorphism.ext; exact pullback.lift_snd _ _ _)
    (fun s m hm hn=>by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact (congrArg (fun h=>h.left) hm).trans
          (pullback.lift_fst (f:=f.left) (g:=g.left) s.fst.left s.snd.left
            (congrArg (fun h=>h.left) s.condition)).symm
      · exact (congrArg (fun h=>h.left) hn).trans
          (pullback.lift_snd (f:=f.left) (g:=g.left) s.fst.left s.snd.left
            (congrArg (fun h=>h.left) s.condition)).symm)

instance hasPullback : HasPullback f g := ⟨⟨⟨cone S f g,coneIsLimit S f g⟩⟩⟩

instance forgetPreserves : PreservesLimit (cospan f g) (Over.forget S) := by
  apply preservesLimit_of_preserves_limit_cone (coneIsLimit S f g)
  exact ((cone S f g).isLimitMapConeEquiv (Over.forget S)).symm
    (pullbackIsPullback f.left g.left)

instance hasPullbacks [HasPullbacks C] : HasPullbacks (Over S) :=
  hasPullbacks_of_hasLimit_cospan (Over S)

local instance hasMappedPullback :
    HasPullback ((Over.forget S).map f) ((Over.forget S).map g) := by
  change HasPullback f.left g.left
  infer_instance

def comparison : (pullback f g).left ≅ pullback f.left g.left :=
  PreservesPullback.iso (Over.forget S) f g

theorem comparison_first : (comparison S f g).hom ≫ pullback.fst f.left g.left=
    (pullback.fst f g).left := PreservesPullback.iso_hom_fst (Over.forget S) f g

theorem comparison_second : (comparison S f g).hom ≫ pullback.snd f.left g.left=
    (pullback.snd f g).left := PreservesPullback.iso_hom_snd (Over.forget S) f g

end Feit.OverPullbacksR8
