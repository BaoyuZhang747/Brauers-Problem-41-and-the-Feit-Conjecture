import Feit.SpecialLinearTriangularSemidirectSchemeR7
import Feit.SpecialLinearCentralizerFunctorR6
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! An independent classical determinant-one block presentation for an actual
embedded F-group. The data are genuine categorical group pullbacks, actual
isomorphisms to the fixed classical matrix models, and their inclusion square.
This defines no arbitrary IsLevi/Ru predicate and assumes no radical recognition.
The fixed published Milne interpretation remains separately source-reviewed.
An algebraically closed extension suffices; the ordered P/U need not descend. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalSpecialLinearLeviPresentationR7

universe u

def scalarExtension (F L : Type u) [CommRing F] [CommRing L] [Algebra F L] :
    Grp (Over (Spec (CommRingCat.of F))) ⥤ Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp

/-- Concrete geometric block data, independently of any original character
or desired source subgroup. No assertion of an abstract unipotent radical is
a field of this structure. -/
structure Presentation (F L : Type u) [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    (I : Type u) [Fintype I] [DecidableEq I] (w : I → ℤ)
    (H G : Grp (Over (Spec (CommRingCat.of F)))) (i : H ⟶ G) where
  positive_rank : 0 < Fintype.card I
  balanced : ∑a,w a=0
  ambientIso : (scalarExtension F L).obj G ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _ => 0)
  lowerIso : (scalarExtension F L).obj H ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L I w
  inclusion_square : (scalarExtension F L).map i ≫ ambientIso.hom=
    lowerIso.hom ≫ SpecialLinearAmbientSchemeR6.ambientInclusion L I w

variable (F L : Type u) [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
  (I : Type u) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (H G : Grp (Over (Spec (CommRingCat.of F)))) (i : H ⟶ G)
  (p : Presentation F L I w H G i)

/-- The SAME diagonal cocharacter in the actual scalar-extended ambient. -/
def cocharacter : IntegerWeightSchemeCocharacterR6.multiplicativeGroup L ⟶
    (scalarExtension F L).obj G :=
  SpecialLinearCocharacterSchemeR6.cocharacter L I w p.balanced ≫ p.ambientIso.inv

theorem cocharacter_model : cocharacter F L I w H G i p ≫ p.ambientIso.hom=
    SpecialLinearCocharacterSchemeR6.cocharacter L I w p.balanced := by
  simp only [cocharacter,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- Every base-algebra inclusion square is forced by the genuine group square. -/
theorem inclusion_point (A : CommAlgCat.{u} L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ ((scalarExtension F L).obj H).X) :
    (f ≫ ((scalarExtension F L).map i).hom.hom) ≫ p.ambientIso.hom.hom.hom=
      (f ≫ p.lowerIso.hom.hom.hom) ≫
        (SpecialLinearAmbientSchemeR6.ambientInclusion L I w).hom.hom := by
  have h := congrArg (fun q => q.hom.hom) p.inclusion_square
  change ((scalarExtension F L).map i).hom.hom ≫ p.ambientIso.hom.hom.hom=
    p.lowerIso.hom.hom.hom ≫ (SpecialLinearAmbientSchemeR6.ambientInclusion L I w).hom.hom at h
  exact (Category.assoc _ _ _).trans ((congrArg (fun q => f ≫ q) h).trans
    (Category.assoc _ _ _).symm)

/-- The independent classical model has the proved semidirect group scheme. -/
def modelDecomposition : SpecialLinearTriangularSemidirectSchemeR7.semidirectGroup L I w ≅
    SpecialLinearTriangularSchemeR6.specialGroup L I w :=
  SpecialLinearTriangularSemidirectSchemeR7.groupIso L I w

end Feit.ClassicalSpecialLinearLeviPresentationR7
