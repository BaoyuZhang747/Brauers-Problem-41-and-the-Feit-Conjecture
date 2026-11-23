import Feit.AlgebraicSchemeOrbitMapR8
import Mathlib.CategoryTheory.Endomorphism

/-! Actual two-sided translations on a group scheme, as scheme
automorphisms. The multiplication convention gives the literal action
x ↦ a*x*b⁻¹ of the product of two groups of rational points.
Every formula holds on maps from an arbitrary scheme over the base.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SchemeGroupTranslationsR8
open AlgebraicSchemeActionR8 AlgebraicSchemeOrbitMapR8
universe u
variable (k : Type u) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))

def translate (a b : base k ⟶ G.X) : G.X ⟶ G.X :=
  (baseMap k G.X ≫ a) * (𝟙 G.X) * (baseMap k G.X ≫ b)⁻¹

theorem translate_point (a b : base k ⟶ G.X)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X) :
    x ≫ translate k G a b = (baseMap k T ≫ a) * x * (baseMap k T ≫ b)⁻¹ := by
  simp only [translate,MonObj.comp_mul,GrpObj.comp_inv,Category.comp_id,
    baseMap_natural_assoc]

theorem translate_one : translate k G 1 1 = 𝟙 G.X := by
  simp [translate,MonObj.comp_one]

theorem translate_comp (a b c d : base k ⟶ G.X) :
    translate k G a b ≫ translate k G c d = translate k G (c*a) (d*b) := by
  rw [translate_point]
  simp only [translate,MonObj.comp_mul,GrpObj.comp_inv]
  group

def automorphism (a b : base k ⟶ G.X) : CategoryTheory.Aut G.X where
  hom := translate k G a b
  inv := translate k G a⁻¹ b⁻¹
  hom_inv_id := by rw [translate_comp,inv_mul_cancel,inv_mul_cancel,translate_one]
  inv_hom_id := by rw [translate_comp,mul_inv_cancel,mul_inv_cancel,translate_one]

def action : ((base k ⟶ G.X) × (base k ⟶ G.X)) →* CategoryTheory.Aut G.X where
  toFun x := automorphism k G x.1 x.2
  map_one' := by
    apply CategoryTheory.Aut.ext
    exact translate_one k G
  map_mul' x y := by
    apply CategoryTheory.Aut.ext
    exact (translate_comp k G y.1 y.2 x.1 x.2).symm

theorem action_point (a b : base k ⟶ G.X)
    (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X) :
    x ≫ (action k G (a,b)).hom = (baseMap k T ≫ a) * x * (baseMap k T ≫ b)⁻¹ :=
  translate_point k G a b T x

end Feit.SchemeGroupTranslationsR8
