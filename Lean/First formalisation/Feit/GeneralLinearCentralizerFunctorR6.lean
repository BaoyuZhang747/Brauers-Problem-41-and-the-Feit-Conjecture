import Feit.GeneralLinearCentralizerSchemeR6
import Feit.GeneralLinearDiagonalSchemeR6
import Feit.GeneralLinearCocharacterPointsR6

/-! The actual affine centralizer inclusion represents centralization of the
actual GL cocharacter over every base algebra and every further base change.
The converse uses the generic Laurent unit, not just rational points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerFunctorR6
open IntegerWeightSchemeCocharacterR6 GeneralLinearDiagonalSchemeR6
open GeneralLinearCocharacterPointsR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def unitEvaluation (A : CommAlgCat.{u} K) (t : Aˣ) : LaurentPolynomial K →ₐ[K] A where
  __ := LaurentPolynomial.eval₂ (algebraMap K A) t
  commutes' r := by
    rw [LaurentPolynomial.algebraMap_apply]
    simpa using LaurentPolynomial.eval₂_C (algebraMap K A) t r

def unitPoint (A : CommAlgCat.{u} K) (t : Aˣ) :
    (algSpec (CommRingCat.of K)).obj (op A) ⟶ (multiplicativeGroup K).X :=
  (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (unitEvaluation K A t)).op

def pointUnit (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (multiplicativeGroup K).X) : Aˣ :=
  Units.map (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom).toMonoidHom
    (variableUnit K)

theorem pointUnit_unitPoint (A : CommAlgCat.{u} K) (t : Aˣ) :
    pointUnit K A (unitPoint K A t)=t := by
  unfold pointUnit unitPoint
  rw [Functor.FullyFaithful.preimage_map]
  apply Units.ext
  change LaurentPolynomial.eval₂ (algebraMap K A) t (LaurentPolynomial.T 1)=t.val
  rw [LaurentPolynomial.eval₂_T]
  simp

theorem coordinate_image (A : CommAlgCat.{u} K) (h : LaurentPolynomial K →ₐ[K] A) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom h).op ≫
        (generalLinearCocharacter K I w).hom.hom)=
      pointCocharacter I w A (Units.map h.toMonoidHom (variableUnit K)) := by
  rw [GeneralLinearAffineGroupR6.pointEquiv_comp,generalLinearCocharacter_point]
  apply Units.ext
  ext i j
  change h ((IntegerWeightCocharacterLaurentR3.coordinates K w).val i j)=_
  rw [IntegerWeightCocharacterLaurentR3.coordinates_matrix,point_matrix]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    rw [← variableUnit_zpow K (w i),← map_zpow]
    rfl
  · simp only [Matrix.diagonal_apply_ne _ hij,map_zero]

theorem cocharacter_image (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (multiplicativeGroup K).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      (f ≫ (generalLinearCocharacter K I w).hom.hom)=
      pointCocharacter I w A (pointUnit K A f) := by
  have hf := (algSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage f
  change (algSpec (CommRingCat.of K)).map
    (CommAlgCat.ofHom (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom)).op=f at hf
  rw [← hf]
  rw [coordinate_image]
  unfold pointUnit
  rw [Functor.FullyFaithful.preimage_map]
  rfl

def constantExtension (A : CommAlgCat.{u} K) : A →ₐ[K] LaurentPolynomial A where
  __ := LaurentPolynomial.C
  commutes' r := (LaurentPolynomial.algebraMap_apply r).symm

/-- This is the group functor centralizer criterion on actual scheme points,
with every extension algebra and every point of the actual multiplicative
group quantified. The representing inclusion and cocharacter are constructed
from their proved coordinate maps. -/
theorem factors_iff_all_points (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶
        (GeneralLinearCentralizerSchemeR6.centralizerGroup K I w).X,
      g ≫ (GeneralLinearCentralizerSchemeR6.inclusion K I w).hom.hom=f) ↔
      ∀ (B : CommAlgCat.{u} K) (e : A ⟶ B)
        (t : (algSpec (CommRingCat.of K)).obj (op B) ⟶ (multiplicativeGroup K).X),
        ((algSpec (CommRingCat.of K)).map e.op ≫ f) *
          (t ≫ (generalLinearCocharacter K I w).hom.hom)=
        (t ≫ (generalLinearCocharacter K I w).hom.hom) *
          ((algSpec (CommRingCat.of K)).map e.op ≫ f) := by
  rw [GeneralLinearCentralizerSchemeR6.factors_iff]
  constructor
  · intro hf B e t
    apply (GeneralLinearAffineGroupR6.pointEquiv K I B).injective
    rw [map_mul,map_mul,GeneralLinearAffineGroupR6.pointEquiv_comp,cocharacter_image]
    exact commutes_of_mem I w B
      (GeneralLinearWeightCentralizerR6.map I w e.hom.toRingHom
        ⟨GeneralLinearAffineGroupR6.pointEquiv K I A f,hf⟩) (pointUnit K B t)
  · intro h
    have hc := h (CommAlgCat.of K (LaurentPolynomial A))
      (CommAlgCat.ofHom (constantExtension K A))
      (unitPoint K (CommAlgCat.of K (LaurentPolynomial A)) (variableUnit A))
    have hm := congrArg
      (GeneralLinearAffineGroupR6.pointEquiv K I (CommAlgCat.of K (LaurentPolynomial A))) hc
    rw [map_mul,map_mul,GeneralLinearAffineGroupR6.pointEquiv_comp,
      cocharacter_image,pointUnit_unitPoint,point_variable] at hm
    apply (GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mpr
    apply (GeneralLinearWeightCentralizerR6.matrix_commutes_iff I w A _).mp
    exact congrArg Units.val hm

end Feit.GeneralLinearCentralizerFunctorR6
