import Feit.SpecialLinearInnerGraphSchemeR8

/-! Literal every-algebra matrix formula for the genuine inner/graph
SL scheme action. Scalar inner matrices act trivially as scheme maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearInnerGraphSchemePointsR8
open SpecialLinearNaturalSchemeMapR8 SpecialLinearAmbientSchemeR6
open SpecialLinearInnerGraphSchemeR8
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)

theorem innerHom_point (h : GeneralLinearGroup I K) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    ambientPointEquiv K I A (x ≫ (innerHom K I h).hom.hom.hom)=
      SpecialLinearConjugateCoordinatesR7.conjugation I A
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A) (ambientPointEquiv K I A x) :=
  innerAut_point K I h A x

theorem action_point_toGL (h : GeneralLinearGroup I K) (a : Multiplicative (ZMod 2))
    (A : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv K I A
      (x ≫ (action K I (⟨h,a⟩ : SemidirectProduct _ _ (matrixGraphHom K I))).hom.hom.hom))=
      GeneralLinearInnerSchemeR7.baseMatrix K I h A*
        (if a=1 then SpecialLinearGroup.toGL (ambientPointEquiv K I A x)
         else GeneralLinearCorrectedGraphR6.inverseTranspose I A
           (SpecialLinearGroup.toGL (ambientPointEquiv K I A x)))*
        (GeneralLinearInnerSchemeR7.baseMatrix K I h A)⁻¹ := by
  rw [action_element]
  by_cases ha : a=1
  · subst a
    rw [map_one,mul_one,if_pos rfl]
    rw [innerHom_point,SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  · rw [show graphHom K I a=graphAut K I from if_neg ha,if_neg ha]
    simp only [CategoryTheory.Aut.Aut_mul_def,Iso.trans_hom,Grp.comp_hom_hom,←Category.assoc]
    rw [innerHom_point,graphAut_point,SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
    congr 2
    exact SpecialLinearCorrectedGraphR6.inverseTransposeValue_toGL I A _

theorem inner_scalar (z : Kˣ) : innerHom K I (GeneralLinearGroup.scalar I z)=1 := by
  apply CategoryTheory.Aut.ext
  apply scheme_hom_ext K I
  intro A x
  change ambientPointEquiv K I A (x ≫
    (SpecialLinearInnerSchemeR8.schemeIso K I (GeneralLinearGroup.scalar I z)).hom.hom.hom)=
      ambientPointEquiv K I A (x ≫ 𝟙 (G).X)
  rw [inner_point]
  simp only [Category.comp_id]
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  have hc : GeneralLinearInnerSchemeR7.baseMatrix K I (GeneralLinearGroup.scalar I z) A=
      GeneralLinearGroup.scalar I (Units.map (algebraMap K A).toMonoidHom z) := by
    apply Units.ext
    ext i j
    change algebraMap K A ((Matrix.scalar I z.val) i j)=
      (Matrix.scalar I (algebraMap K A z.val)) i j
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hc]
  rw [GeneralLinearGroup.scalar_commute,mul_inv_cancel_right]

end Feit.SpecialLinearInnerGraphSchemePointsR8
