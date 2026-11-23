import Feit.SpecialLinearAmbientCoordinateR6
import Feit.SpecialLinearCentralizerSchemeR6

/-! The literal closed subgroup map from the determinant-one weight centralizer
into ambient SL, represented by zero weights. The point square is the original
matrix inclusion, and an actual missing SL point prevents an isomorphism. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SpecialLinearAmbientSchemeR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientCoordinateR6 SpecialLinearWeightProperR6
open SpecialLinearWeightBlocksR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def ambientInclusion : specialGroup K I w ⟶ specialGroup K I (fun _ => 0) :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (ambientBialgHom K I w)).op

theorem ambientInclusion_underlying : (ambientInclusion K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (ambientPullback K I w).toRingHom) := rfl

theorem ambientInclusion_isClosedImmersion :
    IsClosedImmersion (ambientInclusion K I w).hom.hom.left := by
  rw [ambientInclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (ambientPullback_surjective K I w)

theorem ambientInclusion_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    pointEquiv K I (fun _ => 0) A (f ≫ (ambientInclusion K I w).hom.hom)=
      forgetWeights I w A (pointEquiv K I w A f) := by
  have hm : (ambientInclusion K I w).hom.hom=
      (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom (ambientPullback K I w)).op := rfl
  rw [hm]
  rw [pointEquiv_apply,pointEquiv_apply]
  unfold coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact toSpecial_ambientPullback K I w (coordinatePullback K I w A f)

def ambientPointEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _ => 0)).X) ≃*
      Matrix.SpecialLinearGroup I A :=
  (pointEquiv K I (fun _ => 0) A).trans (zeroEquiv I A)

theorem ambientPointEquiv_inclusion (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    ambientPointEquiv K I A (f ≫ (ambientInclusion K I w).hom.hom)=
      (pointEquiv K I w A f).val := by
  change zeroEquiv I A (pointEquiv K I (fun _ => 0) A
    (f ≫ (ambientInclusion K I w).hom.hom))=_
  rw [ambientInclusion_point,zeroEquiv_forgetWeights]

theorem factors_iff (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X,
      g ≫ (ambientInclusion K I w).hom.hom=f) ↔
      ambientPointEquiv K I A f∈specialCentralizer I w A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [ambientPointEquiv_inclusion]
    exact (pointEquiv K I w A g).property
  · intro hf
    let s : specialCentralizer I w A := ⟨ambientPointEquiv K I A f,hf⟩
    refine ⟨(pointEquiv K I w A).symm s,?_⟩
    apply (ambientPointEquiv K I A).injective
    rw [ambientPointEquiv_inclusion,MulEquiv.apply_symm_apply]

theorem ambientInclusion_not_isIso
    (h : specialCentralizer I w K≠⊤) :
    ¬IsIso (ambientInclusion K I w).hom.hom := by
  intro hi
  let := hi
  apply h
  apply top_unique
  intro s _
  let f := (ambientPointEquiv K I (CommAlgCat.of K K)).symm s
  have hf : ∃ g : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶
      (specialGroup K I w).X, g ≫ (ambientInclusion K I w).hom.hom=f :=
    ⟨f ≫ inv (ambientInclusion K I w).hom.hom,by simp⟩
  have hs := (factors_iff K I w (CommAlgCat.of K K) f).mp hf
  simpa only [f,MulEquiv.apply_symm_apply] using hs

end Feit.SpecialLinearAmbientSchemeR6
