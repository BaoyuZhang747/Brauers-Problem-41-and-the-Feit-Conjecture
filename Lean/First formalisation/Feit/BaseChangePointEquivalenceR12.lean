import Feit.GroupSchemeFixedPointActionR8
import Feit.ScalarExtensionHopfPullbackR7
import Mathlib.CategoryTheory.HomCongr

/-! The actual base-change point correspondence, natural in the original
group-scheme map. No Lang or point-bijectivity input is introduced. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.BaseChangePointEquivalenceR12
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
variable (F L : Type) [Field F] [Field L] [Algebra F L]

def sourceIso :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap F L)))).obj (base L) ≅
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 (Spec (CommRingCat.of L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F L)) =
        𝟙 (Spec (CommRingCat.of L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap F L))
    rfl)

def pointEquiv (G0 : Grp (Over (Spec (CommRingCat.of F)))) :
    (base L ⟶ ((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj G0).X) ≃
    ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G0.X) :=
  ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap F L)))).homEquiv
    (base L) G0.X).symm.trans (Iso.homCongr (sourceIso F L) (Iso.refl G0.X))

theorem pointEquiv_naturality (G0 : Grp (Over (Spec (CommRingCat.of F))))
    (f0 : End G0)
    (x : base L ⟶ ((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj G0).X) :
    pointEquiv F L G0
      (pointEnd L ((Over.pullback (Spec.map
        (CommRingCat.ofHom (algebraMap F L)))).mapGrp.map f0) x) =
      pointEquiv F L G0 x ≫ f0.hom.hom := by
  change pointEquiv F L G0 (x ≫
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map f0.hom.hom) = _
  change (sourceIso F L).inv ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap F L)))).homEquiv
        (base L) G0.X).symm (x ≫
          (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).map f0.hom.hom) ≫
      𝟙 G0.X =
    ((sourceIso F L).inv ≫
      ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap F L)))).homEquiv
        (base L) G0.X).symm x ≫ 𝟙 G0.X) ≫ f0.hom.hom
  refine (congrArg (fun t => (sourceIso F L).inv ≫ t ≫ 𝟙 G0.X)
    ((Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap F L)))).homEquiv_naturality_right_symm
      x f0.hom.hom)).trans ?_
  let a := (sourceIso F L).inv
  let v := ((Over.mapPullbackAdj (Spec.map
    (CommRingCat.ofHom (algebraMap F L)))).homEquiv (base L) G0.X).symm x
  let q := f0.hom.hom
  exact (congrArg (fun t => a ≫ t) (Category.comp_id (v ≫ q))).trans
    ((Category.assoc a v q).symm.trans
      (congrArg (fun t => t ≫ q) (congrArg (fun t => a ≫ t) (Category.comp_id v).symm)))

theorem bijective_of_model (G0 : Grp (Over (Spec (CommRingCat.of F))))
    (f0 : End G0)
    (h : Function.Bijective (fun x :
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F L)) ⟶ G0.X =>
        x ≫ f0.hom.hom)) :
    Function.Bijective (pointEnd L ((Over.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap F L)))).mapGrp.map f0)) := by
  constructor
  · intro x y hxy
    apply (pointEquiv F L G0).injective
    apply h.1
    exact (pointEquiv_naturality F L G0 f0 x).symm.trans
      ((congrArg (pointEquiv F L G0) hxy).trans (pointEquiv_naturality F L G0 f0 y))
  · intro y
    obtain ⟨a, ha⟩ := h.2 (pointEquiv F L G0 y)
    refine ⟨(pointEquiv F L G0).symm a, (pointEquiv F L G0).injective ?_⟩
    exact (pointEquiv_naturality F L G0 f0 ((pointEquiv F L G0).symm a)).trans
      ((congrArg (fun t => t ≫ f0.hom.hom) ((pointEquiv F L G0).apply_symm_apply a)).trans ha)

end Feit.BaseChangePointEquivalenceR12
