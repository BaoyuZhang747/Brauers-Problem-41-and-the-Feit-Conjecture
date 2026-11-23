import Feit.SpecialLinearStrictGeneralLinearActionR8
import Feit.SpecialLinearStrictNaturalMapR8
import Feit.SpecialLinearStrictPolynomialSchemeR8
import Feit.SpecialLinearInnerGraphSchemePointsR8

/-! Every actual full GL equality-weight centralizer element normalizes the
strict SL subgroup scheme. The represented automorphism and ambient square
are proved on all commutative base algebras, without a determinant-one guard
on the conjugating matrix and without a point-density argument. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictGeneralLinearSchemeR8
open GeneralLinearWeightCentralizerR6 SpecialLinearWeightedTriangularR6
open SpecialLinearStrictEntriesR6 SpecialLinearStrictPolynomialR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I→ℤ)
local instance strictCommRing : CommRing (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelCommRing K I w
local instance strictAlgebra : Algebra K (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelAlgebra K I w
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup K I w

def onPoints (h : centralizer I w K) (A : Type u) [CommRing A] [Algebra K A] :
    MulAut (strictKernel I w A) :=
  SpecialLinearStrictGeneralLinearActionR8.automorphism I w A
    (GeneralLinearWeightCentralizerR6.map I w (algebraMap K A) h)

theorem onPoints_natural (h : centralizer I w K)
    (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A→ₐ[K]B) (g : strictKernel I w A) :
    kernelMap I w f.toRingHom (onPoints K I w h A g)=
      onPoints K I w h B (kernelMap I w f.toRingHom g) := by
  have hh := SpecialLinearStrictGeneralLinearActionR8.transform_natural I w A f.toRingHom
    (GeneralLinearWeightCentralizerR6.map I w (algebraMap K A) h) g
  have he : GeneralLinearWeightCentralizerR6.map I w f.toRingHom
      (GeneralLinearWeightCentralizerR6.map I w (algebraMap K A) h)=
        GeneralLinearWeightCentralizerR6.map I w (algebraMap K B) h := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact f.commutes (h.val.val i j)
  exact hh.trans (congrArg (fun c : centralizer I w B=>
    SpecialLinearStrictGeneralLinearActionR8.transform I w B c (kernelMap I w f.toRingHom g)) he)

theorem onPoints_inverse (h : centralizer I w K)
    (A : Type u) [CommRing A] [Algebra K A] (g : strictKernel I w A) :
    onPoints K I w h⁻¹ A (onPoints K I w h A g)=g := by
  unfold onPoints
  rw [map_inv]
  exact (SpecialLinearStrictGeneralLinearActionR8.automorphism I w A _).left_inv g

def schemeMap (h : centralizer I w K) : U ⟶ U :=
  SpecialLinearStrictNaturalMapR8.schemeMap K I w w
    (fun A _ _=>(onPoints K I w h A).toMonoidHom)
    (fun A B _ _ _ _ f g=>onPoints_natural K I w h A B f g)

theorem schemeMap_point (h : centralizer I w K) (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I w A (x ≫ (schemeMap K I w h).hom.hom)=
      onPoints K I w h A (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) :=
  SpecialLinearStrictNaturalMapR8.schemeMap_point K I w w _ _ A x

def pointsIso (h : centralizer I w K) : SpecialLinearStrictHopfR6.points K I w ≅
    SpecialLinearStrictHopfR6.points K I w :=
  NatIso.ofComponents (fun A=>(onPoints K I w h A.unop.unop).toMonCatIso) (by
    intro A B f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (onPoints_natural K I w h _ _ f.unop.unop.hom g).symm)

def representedPointsIso (h : centralizer I w K) :
    yonedaMon.obj (Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w)) ≅
      yonedaMon.obj (Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w)) :=
  yonedaMonObjIsoOfRepresentableBy (SpecialLinearStrictHopfR6.coordinateObject K I w)
    (SpecialLinearStrictHopfR6.points K I w) (SpecialLinearStrictHopfR6.represented K I w) ≪≫
    pointsIso K I w h ≪≫
    (yonedaMonObjIsoOfRepresentableBy (SpecialLinearStrictHopfR6.coordinateObject K I w)
      (SpecialLinearStrictHopfR6.points K I w) (SpecialLinearStrictHopfR6.represented K I w)).symm

def coordinateMonIso (h : centralizer I w K) :
    Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) ≅
      Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso K I w h)

def coordinateGroupIso (h : centralizer I w K) :
    Grp.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) ≅
      Grp.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso (coordinateMonIso K I w h)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def automorphism (h : centralizer I w K) : CategoryTheory.Aut U :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (coordinateGroupIso K I w h)

theorem automorphism_hom (h : centralizer I w K) :
    (automorphism K I w h).hom=schemeMap K I w h := rfl

theorem inclusion_square (h : centralizer I w K) :
    SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
      (SpecialLinearInnerGraphSchemeR8.innerHom K I h.val).hom=
        (automorphism K I w h).hom ≫ SpecialLinearStrictAlgebraicR8.inclusion K I w := by
  rw [automorphism_hom]
  apply Grp.hom_ext
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I
    (CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w))).injective
  have hh (A : CommAlgCat.{u} K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (U).X) :
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
        (x ≫ (SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
          (SpecialLinearInnerGraphSchemeR8.innerHom K I h.val).hom).hom.hom)=
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
        (x ≫ (schemeMap K I w h ≫
          SpecialLinearStrictAlgebraicR8.inclusion K I w).hom.hom) := by
    simp only [Grp.comp_hom_hom,←Category.assoc]
    rw [SpecialLinearInnerGraphSchemePointsR8.innerHom_point,
      SpecialLinearStrictPolynomialSchemeR8.inclusion_point,
      SpecialLinearStrictPolynomialSchemeR8.inclusion_point,schemeMap_point]
    rfl
  simpa only [Category.id_comp] using
    hh (CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w)) (𝟙 _)

end Feit.SpecialLinearStrictGeneralLinearSchemeR8
