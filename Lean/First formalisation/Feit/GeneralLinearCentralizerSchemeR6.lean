import Feit.GeneralLinearCentralizerHopfR6
import Feit.GeneralLinearAffineGroupR6

/-! The genuine affine group scheme representing universal Laurent
centralization, with its literal morphism to GL. Its points over each base
algebra are exactly the actual matrix centralizer, naturally identified with
its block GL factors. No connectedness, reductivity or Levi claim is inferred. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCentralizerSchemeR6
open GeneralLinearCentralizerCoordinateR6 GeneralLinearCentralizerHopfR6
open GeneralLinearWeightCentralizerR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev centralizerGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (op (CommHopfAlgCat.of K (CentralizerRing K I w)))

def inclusion : centralizerGroup K I w ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (quotientBialgHom K I w)).op

theorem inclusion_underlying : (inclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (quotientMap K I w).toRingHom) := rfl

def pointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X) ≃*
      centralizer I w A :=
  letI : (algSpec (CommRingCat.of K)).Monoidal :=
    (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).homMulEquiv
    (X := op A) (M := coordinateObject K I w)).symm.trans
    (pointMulEquiv K I w A)

def coordinatePullback (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X) :
    CentralizerRing K I w →ₐ[K] A :=
  ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f).unop.hom

theorem pointEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X) :
    pointEquiv K I w A f=toCentralizer K I w (coordinatePullback K I w A f) := rfl

theorem pointEquiv_entry (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X)
    (i j : I) :
    (pointEquiv K I w A f).val i j=
      coordinatePullback K I w A f (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)) := by
  rw [pointEquiv_apply,toCentralizer_entry]

theorem pointEquiv_symm_underlying (A : CommAlgCat.{u} K)
    (g : centralizer I w A) :
    ((pointEquiv K I w A).symm g).left=
      Spec.map (CommRingCat.ofHom (fromCentralizer K I w g).toRingHom) := rfl

theorem coordinatePullback_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X)
    (g : A ⟶ B) :
    coordinatePullback K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      g.hom.comp (coordinatePullback K I w A f) := by
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem pointEquiv_comp (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X)
    (g : A ⟶ B) :
    pointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      GeneralLinearWeightCentralizerR6.map I w g.hom.toRingHom (pointEquiv K I w A f) := by
  rw [pointEquiv_apply,coordinatePullback_comp,toCentralizer_comp,pointEquiv_apply]

theorem inclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (inclusion K I w).hom.hom)=
      (pointEquiv K I w A f).val := by
  rw [GeneralLinearAffineGroupR6.pointEquiv_apply,pointEquiv_apply]
  unfold GeneralLinearAffineGroupR6.coordinatePullback
  change GeneralLinearCoordinateAlgebraR6.toMatrix K I
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (quotientMap K I w)).op)).unop.hom)=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

/-- A GL point factors through this actual scheme morphism exactly when it
commutes with the universal Laurent cocharacter after coefficient extension. -/
theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X,
      g ≫ (inclusion K I w).hom.hom=f) ↔
      GeneralLinearAffineGroupR6.pointEquiv K I A f∈centralizer I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [inclusion_point]
    exact (pointEquiv K I w A g).property
  · intro hf
    refine ⟨(pointEquiv K I w A).symm ⟨GeneralLinearAffineGroupR6.pointEquiv K I A f,hf⟩,?_⟩
    apply (GeneralLinearAffineGroupR6.pointEquiv K I A).injective
    rw [inclusion_point,MulEquiv.apply_symm_apply]

/-- Actual points of the representing scheme, with their block matrices. -/
def blockPointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X) ≃*
      GeneralLinearWeightBlocksR6.Factors I w A :=
  (pointEquiv K I w A).trans (GeneralLinearWeightBlocksR6.centralizerEquiv I w A)

theorem blockPointEquiv_natural (A B : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (centralizerGroup K I w).X)
    (g : A ⟶ B) :
    blockPointEquiv K I w B ((algSpec (CommRingCat.of K)).map g.op ≫ f)=
      GeneralLinearWeightBlocksR6.factorsMap I w g.hom.toRingHom (blockPointEquiv K I w A f) := by
  change GeneralLinearWeightBlocksR6.centralizerEquiv I w B
    (pointEquiv K I w B _)=_
  rw [pointEquiv_comp,GeneralLinearWeightBlocksR6.centralizerEquiv_natural]
  rfl

end Feit.GeneralLinearCentralizerSchemeR6
