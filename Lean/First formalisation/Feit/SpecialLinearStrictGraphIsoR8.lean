import Feit.SpecialLinearStrictWordEquivR8
import Feit.SpecialLinearStrictPolynomialSchemeR8

/-! The literal graph/permutation transformation is a group-scheme
isomorphism between the two strict weighted kernels. Its inverse is induced
by the already constructed natural all-ring group equivalence. No Frobenius
power, image assumption, or nonreduced-point restriction is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictGraphIsoR8
open SpecialLinearWeightedTriangularR6 SpecialLinearStrictEntriesR6
open SpecialLinearStrictWordEquivR8 SpecialLinearStrictPolynomialR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (b : Bool) (e : Equiv.Perm I)

local instance sourceCommRing : CommRing (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelCommRing K I w
local instance sourceAlgebra : Algebra K (SpecialLinearStrictCoordinateR6.KernelRing K I w) :=
  SpecialLinearStrictHopfR6.kernelAlgebra K I w

theorem inverse_natural (A B : Type u) [CommRing A] [CommRing B]
    (f : A →+* B) (g : strictKernel I (targetWeight I w b e) A) :
    kernelMap I w f ((equiv I w b e A).symm g) =
      (equiv I w b e B).symm (kernelMap I (targetWeight I w b e) f g) := by
  apply (equiv I w b e B).injective
  change transform I w b e B (kernelMap I w f ((equiv I w b e A).symm g)) = _
  rw [← transform_natural]
  change kernelMap I (targetWeight I w b e) f
      ((equiv I w b e A) ((equiv I w b e A).symm g)) = _
  simp only [MulEquiv.apply_symm_apply]

def forward : SpecialLinearStrictSchemeR6.kernelGroup K I w ⟶
    SpecialLinearStrictSchemeR6.kernelGroup K I (targetWeight I w b e) :=
  SpecialLinearStrictNaturalMapR8.schemeMap K I w (targetWeight I w b e)
    (fun A _ _ => (equiv I w b e A).toMonoidHom)
    (fun A B _ _ _ _ f g => transform_natural I w b e A B f.toRingHom g)

def backward : SpecialLinearStrictSchemeR6.kernelGroup K I (targetWeight I w b e) ⟶
    SpecialLinearStrictSchemeR6.kernelGroup K I w :=
  SpecialLinearStrictNaturalMapR8.schemeMap K I (targetWeight I w b e) w
    (fun A _ _ => (equiv I w b e A).symm.toMonoidHom)
    (fun A B _ _ _ _ f g => inverse_natural I w b e A B f.toRingHom g)

theorem forward_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I (targetWeight I w b e) A
      (x ≫ (forward K I w b e).hom.hom) =
      equiv I w b e A (SpecialLinearStrictSchemeR6.pointEquiv K I w A x) :=
  SpecialLinearStrictNaturalMapR8.schemeMap_point K I w (targetWeight I w b e) _ _ A x

theorem backward_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictSchemeR6.kernelGroup K I (targetWeight I w b e)).X) :
    SpecialLinearStrictSchemeR6.pointEquiv K I w A
      (x ≫ (backward K I w b e).hom.hom) =
      (equiv I w b e A).symm
        (SpecialLinearStrictSchemeR6.pointEquiv K I (targetWeight I w b e) A x) :=
  SpecialLinearStrictNaturalMapR8.schemeMap_point K I (targetWeight I w b e) w _ _ A x

def pointsIso : SpecialLinearStrictHopfR6.points K I w ≅
    SpecialLinearStrictHopfR6.points K I (targetWeight I w b e) :=
  NatIso.ofComponents (fun A => (equiv I w b e A.unop.unop).toMonCatIso) (by
    intro A B f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (transform_natural I w b e _ _ f.unop.unop.hom.toRingHom g).symm)

def representedPointsIso :
    yonedaMon.obj (Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w)) ≅
      yonedaMon.obj (Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I (targetWeight I w b e))) :=
  yonedaMonObjIsoOfRepresentableBy (SpecialLinearStrictHopfR6.coordinateObject K I w)
      (SpecialLinearStrictHopfR6.points K I w) (SpecialLinearStrictHopfR6.represented K I w) ≪≫
    pointsIso K I w b e ≪≫
    (yonedaMonObjIsoOfRepresentableBy (SpecialLinearStrictHopfR6.coordinateObject K I (targetWeight I w b e))
      (SpecialLinearStrictHopfR6.points K I (targetWeight I w b e))
      (SpecialLinearStrictHopfR6.represented K I (targetWeight I w b e))).symm

def coordinateMonIso :
    Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) ≅
      Mon.mk (SpecialLinearStrictHopfR6.coordinateObject K I (targetWeight I w b e)) :=
  yonedaMonFullyFaithful.preimageIso (representedPointsIso K I w b e)

def coordinateGroupIso :
    Grp.mk (SpecialLinearStrictHopfR6.coordinateObject K I w) ≅
      Grp.mk (SpecialLinearStrictHopfR6.coordinateObject K I (targetWeight I w b e)) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat.{u} K)ᵒᵖ)).preimageIso (coordinateMonIso K I w b e)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def schemeIso : SpecialLinearStrictSchemeR6.kernelGroup K I w ≅
    SpecialLinearStrictSchemeR6.kernelGroup K I (targetWeight I w b e) :=
  ((algSpec (CommRingCat.of K)).mapGrp).mapIso (coordinateGroupIso K I w b e)

theorem schemeIso_hom : (schemeIso K I w b e).hom = forward K I w b e := rfl

theorem schemeIso_inv : (schemeIso K I w b e).inv = backward K I w b e := rfl

theorem forward_backward : forward K I w b e ≫ backward K I w b e = 𝟙 _ :=
  (schemeIso K I w b e).hom_inv_id

theorem backward_forward : backward K I w b e ≫ forward K I w b e = 𝟙 _ :=
  (schemeIso K I w b e).inv_hom_id

def ambientIso : SpecialLinearStrictAlgebraicR8.ambientGroup K I ≅
    SpecialLinearStrictAlgebraicR8.ambientGroup K I :=
  (if b then SpecialLinearPolynomialSchemeR8.graphIso K I else Iso.refl _) ≪≫
    SpecialLinearPolynomialSchemeR8.reindexIso K I e

theorem ambient_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearStrictAlgebraicR8.ambientGroup K I).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
      (x ≫ (ambientIso K I b e).hom.hom.hom) =
      ambient I b e A (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A x) := by
  cases b
  · simp only [ambientIso, Bool.false_eq_true, ↓reduceIte, Iso.trans_hom, Iso.refl_hom,
      Category.id_comp, SpecialLinearPolynomialSchemeR8.reindexIso,
      ambient, MulEquiv.trans_apply, MulEquiv.refl_apply]
    exact SpecialLinearPolynomialSchemeR8.reindex_point K I e A x
  · simp only [ambientIso, ↓reduceIte, Iso.trans_hom,
      SpecialLinearPolynomialSchemeR8.graphIso, SpecialLinearPolynomialSchemeR8.reindexIso,
      Grp.comp_hom_hom, ← Category.assoc, ambient, MulEquiv.trans_apply]
    exact (SpecialLinearPolynomialSchemeR8.reindex_point K I e A
      (x ≫ (SpecialLinearPolynomialSchemeR8.graph K I).hom.hom)).trans
      (congrArg (SpecialLinearCorrectedGraphR6.reindex I A e)
        (SpecialLinearPolynomialSchemeR8.graph_point K I A x))

theorem inclusion_square :
    SpecialLinearStrictAlgebraicR8.inclusion K I w ≫ (ambientIso K I b e).hom =
      (schemeIso K I w b e).hom ≫
        SpecialLinearStrictAlgebraicR8.inclusion K I (targetWeight I w b e) := by
  apply Grp.hom_ext
  let A := CommAlgCat.of K (SpecialLinearStrictCoordinateR6.KernelRing K I w)
  apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A).injective
  have hh (B : CommAlgCat.{u} K)
      (x : (algSpec (CommRingCat.of K)).obj (op B) ⟶
        (SpecialLinearStrictSchemeR6.kernelGroup K I w).X) :
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I B
        (x ≫ (SpecialLinearStrictAlgebraicR8.inclusion K I w ≫
          (ambientIso K I b e).hom).hom.hom) =
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I B
        (x ≫ ((schemeIso K I w b e).hom ≫
          SpecialLinearStrictAlgebraicR8.inclusion K I (targetWeight I w b e)).hom.hom) := by
    simp only [Grp.comp_hom_hom, ← Category.assoc]
    rw [ambient_point, SpecialLinearStrictPolynomialSchemeR8.inclusion_point,
      SpecialLinearStrictPolynomialSchemeR8.inclusion_point]
    change _ = underlying I (targetWeight I w b e) B
      (SpecialLinearStrictSchemeR6.pointEquiv K I (targetWeight I w b e) B
        (x ≫ (forward K I w b e).hom.hom))
    rw [forward_point]
    exact (transform_val I w b e B _).symm
  simpa only [Category.id_comp] using hh A (𝟙 _)

end Feit.SpecialLinearStrictGraphIsoR8
