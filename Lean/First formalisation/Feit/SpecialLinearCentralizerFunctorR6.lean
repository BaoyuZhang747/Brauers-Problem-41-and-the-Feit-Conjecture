import Feit.SpecialLinearCocharacterSchemeR6

/-! The actual closed SL subgroup represents the centralizer of the constructed
SL cocharacter on every base algebra and after every further base change.
The converse uses the universal Laurent unit, not only rational points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearCentralizerFunctorR6
open SpecialLinearCocharacterSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearCentralizerSchemeR6 SpecialLinearWeightBlocksR6
open GeneralLinearCocharacterPointsR6 GeneralLinearCentralizerFunctorR6
open IntegerWeightSchemeCocharacterR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (hw : ∑i,w i=0)

theorem factors_iff_all_points (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (ambientInclusion K I w).hom.hom=f) ↔
      ∀ (B : CommAlgCat.{u} K) (e : A ⟶ B)
        (t : (algSpec (CommRingCat.of K)).obj (op B) ⟶ (multiplicativeGroup K).X),
        ((algSpec (CommRingCat.of K)).map e.op ≫ f) *
          (t ≫ (SpecialLinearCocharacterSchemeR6.cocharacter K I w hw).hom.hom)=
        (t ≫ (SpecialLinearCocharacterSchemeR6.cocharacter K I w hw).hom.hom) *
          ((algSpec (CommRingCat.of K)).map e.op ≫ f) := by
  rw [SpecialLinearAmbientSchemeR6.factors_iff]
  constructor
  · intro hf B e t
    apply (ambientPointEquiv K I B).injective
    apply Matrix.SpecialLinearGroup.toGL_injective
    simp only [map_mul]
    rw [ambientPointEquiv_comp K I A B f e,
      SpecialLinearCocharacterSchemeR6.cocharacter_image K I w hw B t,toGL_map]
    exact commutes_of_mem I w B
      (GeneralLinearWeightCentralizerR6.map I w e.hom.toRingHom
        ⟨Matrix.SpecialLinearGroup.toGL (ambientPointEquiv K I A f),hf⟩) (pointUnit K B t)
  · intro h
    have hc := h (CommAlgCat.of K (LaurentPolynomial A))
      (CommAlgCat.ofHom (constantExtension K A))
      (unitPoint K (CommAlgCat.of K (LaurentPolynomial A)) (variableUnit A))
    have hm := congrArg (fun p => Matrix.SpecialLinearGroup.toGL
      (ambientPointEquiv K I (CommAlgCat.of K (LaurentPolynomial A)) p)) hc
    simp only [map_mul] at hm
    rw [ambientPointEquiv_comp K I A (CommAlgCat.of K (LaurentPolynomial A)) f
        (CommAlgCat.ofHom (constantExtension K A)),
      SpecialLinearCocharacterSchemeR6.cocharacter_image K I w hw
        (CommAlgCat.of K (LaurentPolynomial A))
        (unitPoint K (CommAlgCat.of K (LaurentPolynomial A)) (variableUnit A)),
      toGL_map,pointUnit_unitPoint,point_variable] at hm
    change Matrix.SpecialLinearGroup.toGL (ambientPointEquiv K I A f)∈
      GeneralLinearWeightCentralizerR6.centralizer I w A
    apply (GeneralLinearWeightCentralizerR6.mem_centralizer I w A _).mpr
    apply (GeneralLinearWeightCentralizerR6.matrix_commutes_iff I w A _).mp
    exact congrArg Units.val hm

end Feit.SpecialLinearCentralizerFunctorR6
