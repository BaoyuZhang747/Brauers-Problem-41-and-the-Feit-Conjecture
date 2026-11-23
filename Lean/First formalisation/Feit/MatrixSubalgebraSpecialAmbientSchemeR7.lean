import Feit.MatrixSubalgebraSpecialAmbientCoordinateR7
import Feit.MatrixSubalgebraSpecialSchemeR7
import Feit.SpecialLinearAmbientSchemeR6

/-! The actual matrix-subalgebra determinant-one group is a closed subgroup of
ambient SL. Every algebra-valued point is the literal matrix inclusion. A
missing actual F-point obstructs an isomorphism of these actual schemes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.MatrixSubalgebraSpecialAmbientSchemeR7
open MatrixSubalgebraSpecialAmbientCoordinateR7 MatrixSubalgebraSpecialCoordinateR7
open MatrixSubalgebraSpecialSchemeR7 MatrixSubalgebraSpecialFunctorR7
open SpecialLinearWeightProperR6

universe u
variable (F I : Type u) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))

def ambientInclusion : specialGroup F I B ⟶
    SpecialLinearCentralizerSchemeR6.specialGroup F I (fun _ => 0) :=
  (hopfSpec (CommRingCat.of F)).map (CommHopfAlgCat.ofHom (ambientBialgHom F I B)).op

theorem ambientInclusion_underlying : (ambientInclusion F I B).hom.hom.left=
    Spec.map (CommRingCat.ofHom (ambientPullback F I B).toRingHom) := rfl

theorem ambientInclusion_isClosedImmersion :
    IsClosedImmersion (ambientInclusion F I B).hom.hom.left := by
  rw [ambientInclusion_underlying]
  exact IsClosedImmersion.spec_of_surjective _ (ambientPullback_surjective F I B)

theorem ambientInclusion_point (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) :
    SpecialLinearCentralizerSchemeR6.pointEquiv F I (fun _ => 0) A
      (f ≫ (ambientInclusion F I B).hom.hom)=
        (zeroEquiv I A).symm (pointEquiv F I B A f).val := by
  have hm : (ambientInclusion F I B).hom.hom=
      (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (ambientPullback F I B)).op := rfl
  rw [hm,SpecialLinearCentralizerSchemeR6.pointEquiv_apply,pointEquiv_apply]
  unfold SpecialLinearCentralizerSchemeR6.coordinatePullback coordinatePullback
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact toSpecial_ambientPullback F I B (coordinatePullback F I B A f)

theorem ambientPointEquiv_inclusion (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X) :
    SpecialLinearAmbientSchemeR6.ambientPointEquiv F I A (f ≫ (ambientInclusion F I B).hom.hom)=
      (pointEquiv F I B A f).val := by
  change zeroEquiv I A (SpecialLinearCentralizerSchemeR6.pointEquiv F I (fun _ => 0) A
    (f ≫ (ambientInclusion F I B).hom.hom))=_
  rw [ambientInclusion_point,MulEquiv.apply_symm_apply]

theorem factors_iff (A : CommAlgCat.{u} F)
    (f : (algSpec (CommRingCat.of F)).obj (op A) ⟶
      (SpecialLinearCentralizerSchemeR6.specialGroup F I (fun _ => 0)).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I B).X,
      g ≫ (ambientInclusion F I B).hom.hom=f) ↔
        SpecialLinearAmbientSchemeR6.ambientPointEquiv F I A f∈specialPoints F I B A := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [ambientPointEquiv_inclusion]
    exact (pointEquiv F I B A g).property
  · intro hf
    let s : specialPoints F I B A := ⟨SpecialLinearAmbientSchemeR6.ambientPointEquiv F I A f,hf⟩
    refine ⟨(pointEquiv F I B A).symm s,?_⟩
    apply (SpecialLinearAmbientSchemeR6.ambientPointEquiv F I A).injective
    rw [ambientPointEquiv_inclusion,MulEquiv.apply_symm_apply]

theorem ambientInclusion_not_isIso (h : specialPoints F I B F≠⊤) :
    ¬IsIso (ambientInclusion F I B).hom.hom := by
  intro hi
  let := hi
  apply h
  apply top_unique
  intro s _
  let f := (SpecialLinearAmbientSchemeR6.ambientPointEquiv F I (CommAlgCat.of F F)).symm s
  have hf : ∃ g : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (specialGroup F I B).X, g ≫ (ambientInclusion F I B).hom.hom=f :=
    ⟨f ≫ inv (ambientInclusion F I B).hom.hom,by simp⟩
  have hs := (factors_iff F I B (CommAlgCat.of F F) f).mp hf
  simpa only [f,MulEquiv.apply_symm_apply] using hs

end Feit.MatrixSubalgebraSpecialAmbientSchemeR7
