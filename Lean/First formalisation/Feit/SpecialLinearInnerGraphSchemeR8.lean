import Feit.SpecialLinearInnerSchemeR8
import Feit.SpecialLinearPolynomialSchemeR8
import Feit.LinearGraphFieldWordsR6
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.SemidirectProduct

/-! Inner and graph automorphisms of the actual SL group scheme, with
their genuine composition laws. Every equality is checked on all base
algebras through the represented matrix functor; no point-density argument.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearInnerGraphSchemeR8
open SpecialLinearNaturalSchemeMapR8 SpecialLinearAmbientSchemeR6
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)

theorem inner_point (h : GeneralLinearGroup I K) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv K I A (x ≫ (SpecialLinearInnerSchemeR8.schemeIso K I h).hom.hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A) (ambientPointEquiv K I A x) :=
  congrArg Subtype.val (SpecialLinearInnerSchemeR8.schemeIso_point K I h A x)

def innerAut (h : GeneralLinearGroup I K) : CategoryTheory.Aut G :=
  SpecialLinearInnerSchemeR8.schemeIso K I h

def graphAut : CategoryTheory.Aut G := SpecialLinearPolynomialSchemeR8.graphIso K I

theorem innerAut_point (h : GeneralLinearGroup I K) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv K I A (x ≫ (innerAut K I h).hom.hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A) (ambientPointEquiv K I A x) :=
  inner_point K I h A x

theorem graphAut_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv K I A (x ≫ (graphAut K I).hom.hom.hom)=
      SpecialLinearCorrectedGraphR6.inverseTranspose I A (ambientPointEquiv K I A x) :=
  SpecialLinearPolynomialSchemeR8.graph_point K I A x

theorem inner_one : innerAut K I 1=1 := by
  apply CategoryTheory.Aut.ext
  apply scheme_hom_ext K I
  intro A x
  change ambientPointEquiv K I A (x ≫ (SpecialLinearInnerSchemeR8.schemeIso K I 1).hom.hom.hom)=
    ambientPointEquiv K I A (x ≫ 𝟙 (G).X)
  rw [inner_point]
  simp only [Category.comp_id]
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  simp only [GeneralLinearInnerSchemeR7.baseMatrix,map_one,inv_one,one_mul,mul_one]

set_option maxHeartbeats 800000 in
theorem inner_mul (h j : GeneralLinearGroup I K) :
    innerAut K I (h*j)=innerAut K I h*innerAut K I j := by
  apply CategoryTheory.Aut.ext
  apply scheme_hom_ext K I
  intro A x
  simp only [CategoryTheory.Aut.Aut_mul_def,Iso.trans_hom,Grp.comp_hom_hom,←Category.assoc]
  rw [innerAut_point,innerAut_point,innerAut_point]
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  simp only [GeneralLinearInnerSchemeR7.baseMatrix,map_mul,_root_.mul_inv_rev,mul_assoc]

def innerHom : GeneralLinearGroup I K→*CategoryTheory.Aut G where
  toFun := innerAut K I
  map_one' := inner_one K I
  map_mul' := inner_mul K I

theorem graph_square : graphAut K I*graphAut K I=1 := by
  apply CategoryTheory.Aut.ext
  exact SpecialLinearPolynomialSchemeR8.graph_involution K I

set_option maxHeartbeats 800000 in
theorem graph_inner (h : GeneralLinearGroup I K) :
    graphAut K I*innerHom K I h=
      innerHom K I (GeneralLinearCorrectedGraphR6.inverseTranspose I K h)*
        graphAut K I := by
  change graphAut K I*innerAut K I h=
    innerAut K I (GeneralLinearCorrectedGraphR6.inverseTranspose I K h)*graphAut K I
  apply CategoryTheory.Aut.ext
  apply scheme_hom_ext K I
  intro A x
  simp only [CategoryTheory.Aut.Aut_mul_def,Iso.trans_hom,Grp.comp_hom_hom,←Category.assoc]
  rw [graphAut_point,innerAut_point,innerAut_point,graphAut_point]
  apply SpecialLinearGroup.toGL_injective
  have hg (y : SpecialLinearGroup I A) : SpecialLinearGroup.toGL
      (SpecialLinearCorrectedGraphR6.inverseTranspose I A y)=
      GeneralLinearCorrectedGraphR6.inverseTranspose I A (SpecialLinearGroup.toGL y) :=
    SpecialLinearCorrectedGraphR6.inverseTransposeValue_toGL I A y
  have hb : GeneralLinearInnerSchemeR7.baseMatrix K I
      (GeneralLinearCorrectedGraphR6.inverseTranspose I K h) A=
      GeneralLinearCorrectedGraphR6.inverseTranspose I A
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A) := by
    apply Units.ext
    rfl
  rw [hg,SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    SpecialLinearConjugateCoordinatesR7.conjugation_toGL,hg,hb,map_mul,map_mul,map_inv]

def graphHom : Multiplicative (ZMod 2)→*CategoryTheory.Aut G where
  toFun a := if a=1 then 1 else graphAut K I
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl <;>
      rcases LinearGraphFieldWordsR6.graph_coordinate_cases b with rfl|rfl <;>
      simp only [show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,
        show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd (1:ZMod 2)=1 by decide,
        one_mul,mul_one,if_pos,ite_false,graph_square K I]

def matrixGraphHom : Multiplicative (ZMod 2)→*MulAut (GeneralLinearGroup I K) where
  toFun a := if a=1 then 1 else GeneralLinearCorrectedGraphR6.inverseTranspose I K
  map_one' := if_pos rfl
  map_mul' a b := by
    have hg : (GeneralLinearCorrectedGraphR6.inverseTranspose I K)*
        (GeneralLinearCorrectedGraphR6.inverseTranspose I K)=1 := by
      apply MulEquiv.ext
      intro g
      exact (GeneralLinearCorrectedGraphR6.inverseTranspose I K).left_inv g
    rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl <;>
      rcases LinearGraphFieldWordsR6.graph_coordinate_cases b with rfl|rfl <;>
      simp only [show Multiplicative.ofAdd (1:ZMod 2)≠1 by decide,
        show Multiplicative.ofAdd (1:ZMod 2)*Multiplicative.ofAdd (1:ZMod 2)=1 by decide,
        one_mul,mul_one,if_pos,ite_false,hg]

theorem equivariance (a : Multiplicative (ZMod 2)) (h : GeneralLinearGroup I K) :
    innerHom K I (matrixGraphHom K I a h)=
      graphHom K I a*innerHom K I h*(graphHom K I a)⁻¹ := by
  rcases LinearGraphFieldWordsR6.graph_coordinate_cases a with rfl|rfl
  · rw [map_one,map_one,MulAut.one_apply,one_mul,inv_one,mul_one]
  · change innerHom K I (GeneralLinearCorrectedGraphR6.inverseTranspose I K h)=
      graphAut K I*innerHom K I h*
        (graphAut K I)⁻¹
    rw [graph_inner,mul_inv_cancel_right]

def action : SemidirectProduct (GeneralLinearGroup I K) (Multiplicative (ZMod 2))
    (matrixGraphHom K I)→*CategoryTheory.Aut G :=
  SemidirectProduct.lift (innerHom K I) (graphHom K I) (fun a=>by
    apply MonoidHom.ext
    intro h
    exact equivariance K I a h)

theorem action_element (h : GeneralLinearGroup I K) (a : Multiplicative (ZMod 2)) :
    action K I (⟨h,a⟩ : SemidirectProduct _ _ (matrixGraphHom K I))=
      innerHom K I h*graphHom K I a := rfl

end Feit.SpecialLinearInnerGraphSchemeR8
