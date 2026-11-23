import Feit.SpecialLinearCocharacterHopfR6
import Feit.SpecialLinearAmbientSchemeR6
import Feit.GeneralLinearCentralizerFunctorR6

/-! A balanced integer-weight cocharacter is an actual group-scheme map into
ambient SL. Its universal and arbitrary-base-algebra points are the original
special-linear diagonal matrices. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearCocharacterSchemeR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientSchemeR6 SpecialLinearCocharacterHopfR6
open SpecialLinearWeightProperR6 GeneralLinearCocharacterPointsR6
open GeneralLinearCentralizerFunctorR6 IntegerWeightSchemeCocharacterR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

def cocharacter (w : I → ℤ) (hw : ∑i,w i=0) :
    multiplicativeGroup K ⟶ specialGroup K I (fun _ => 0) :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (cocharacterBialgHom K I w hw)).op

theorem cocharacter_underlying (w : I → ℤ) (hw : ∑i,w i=0) :
    (cocharacter K I w hw).hom.hom=
      (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (cocharacterPullback K I w hw)).op := rfl

theorem ambientPointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _ => 0)).X) :
    ambientPointEquiv K I A f=(pointEquiv K I (fun _ => 0) A f).val := rfl

theorem cocharacter_point (w : I → ℤ) (hw : ∑i,w i=0) :
    ambientPointEquiv K I (CommAlgCat.of K (LaurentPolynomial K))
      (cocharacter K I w hw).hom.hom=
      SpecialLinearLaurentCentralizerR6.coordinates I w K hw := by
  rw [cocharacter_underlying,ambientPointEquiv_apply,pointEquiv_apply]
  unfold SpecialLinearCentralizerSchemeR6.coordinatePullback
  rw [Functor.FullyFaithful.preimage_map]
  exact toSpecial_cocharacterPullback K I w hw

theorem ambientPointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _ => 0)).X)
    (g : A ⟶ B) :
    ambientPointEquiv K I B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      Matrix.SpecialLinearGroup.map g.hom.toRingHom (ambientPointEquiv K I A f) := by
  change zeroEquiv I B (pointEquiv K I (fun _ => 0) B
    ((algSpec (CommRingCat.of K)).map g.op ≫ f))=_
  rw [pointEquiv_comp]
  rfl

theorem toGL_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (g : Matrix.SpecialLinearGroup I A) :
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map f g)=
      Matrix.GeneralLinearGroup.map f (Matrix.SpecialLinearGroup.toGL g) := Units.ext rfl

theorem cocharacter_coordinate_image (w : I → ℤ) (hw : ∑i,w i=0)
    (A : CommAlgCat.{u} K) (h : LaurentPolynomial K →ₐ[K] A) :
    Matrix.SpecialLinearGroup.toGL (ambientPointEquiv K I A
      ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom h).op ≫
        (cocharacter K I w hw).hom.hom))=
      pointCocharacter I w A (Units.map h.toMonoidHom (variableUnit K)) := by
  rw [ambientPointEquiv_comp,cocharacter_point,toGL_map,
    SpecialLinearLaurentCentralizerR6.coordinates_toGL]
  apply Units.ext
  ext i j
  change h (Matrix.diagonal (fun k => (LaurentPolynomial.T (w k):LaurentPolynomial K)) i j)=_
  rw [point_matrix]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    rw [← variableUnit_zpow K (w i),← map_zpow]
    rfl
  · simp only [Matrix.diagonal_apply_ne _ hij,map_zero]

theorem cocharacter_image (w : I → ℤ) (hw : ∑i,w i=0)
    (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (multiplicativeGroup K).X) :
    Matrix.SpecialLinearGroup.toGL (ambientPointEquiv K I A
      (f ≫ (cocharacter K I w hw).hom.hom))=
      pointCocharacter I w A (pointUnit K A f) := by
  have hf := (algSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage f
  change (algSpec (CommRingCat.of K)).map
    (CommAlgCat.ofHom (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom)).op=f at hf
  rw [← hf,cocharacter_coordinate_image]
  unfold pointUnit
  rw [Functor.FullyFaithful.preimage_map]
  rfl

end Feit.SpecialLinearCocharacterSchemeR6
