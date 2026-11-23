import Feit.MatrixSubalgebraUnitFunctorR7
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The actual determinant-one subgroup of the matrix algebra unit functor.
It is a literal subgroup of SL on every test algebra and its inclusion into
the unit functor has precisely the determinant kernel as its image. -/

noncomputable section
namespace Feit.MatrixSubalgebraSpecialFunctorR7
open Matrix MatrixSubalgebraUnitFunctorR7

variable (F I : Type*) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F)) (A : Type*) [CommRing A] [Algebra F A]

def specialPoints : Subgroup (SpecialLinearGroup I A) :=
  (points F A I B).comap SpecialLinearGroup.toGL

def determinant : points F A I B →* Aˣ :=
  GeneralLinearGroup.det.comp (points F A I B).subtype

def inclusion : specialPoints F I B A →* points F A I B where
  toFun g := ⟨SpecialLinearGroup.toGL g.val,g.property⟩
  map_one' := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_mul' g h := Subtype.ext (map_mul SpecialLinearGroup.toGL g.val h.val)

theorem inclusion_injective : Function.Injective (inclusion F I B A) := by
  intro g h he
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  exact congrArg Subtype.val he

theorem determinant_ker : (determinant F I B A).ker=(inclusion F I B A).range := by
  ext g
  change determinant F I B A g=1 ↔ ∃ h,inclusion F I B A h=g
  constructor
  · intro hg
    let s : SpecialLinearGroup I A := ⟨g.val.val,congrArg Units.val hg⟩
    have hs : SpecialLinearGroup.toGL s=g.val := Units.ext rfl
    have hm : s∈specialPoints F I B A := by
      change SpecialLinearGroup.toGL s∈points F A I B
      rw [hs]
      exact g.property
    exact ⟨⟨s,hm⟩,Subtype.ext hs⟩
  · rintro ⟨s,rfl⟩
    exact Units.ext s.val.property

variable (C : Type*) [CommRing C] [Algebra F C]

def map (f : A →ₐ[F] C) : specialPoints F I B A →* specialPoints F I B C where
  toFun g := ⟨SpecialLinearGroup.map f.toRingHom g.val,by
    change SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom g.val)∈points F C I B
    have he : SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom g.val)=
        Units.map f.mapMatrix.toMonoidHom (SpecialLinearGroup.toGL g.val) := Units.ext rfl
    rw [he]
    exact points_map_mem F A I B C f (SpecialLinearGroup.toGL g.val) g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem map_val (f : A →ₐ[F] C) (g : specialPoints F I B A) :
    (map F I B A C f g).val=SpecialLinearGroup.map f.toRingHom g.val := rfl

theorem inclusion_map (f : A →ₐ[F] C) (g : specialPoints F I B A) :
    inclusion F I B C (map F I B A C f g)=
      pointsMap F A I B C f (inclusion F I B A g) := by
  apply Subtype.ext
  apply Units.ext
  rfl

theorem map_id (g : specialPoints F I B A) : map F I B A A (AlgHom.id F A) g=g := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem map_comp (D : Type*) [CommRing D] [Algebra F D]
    (f : A →ₐ[F] C) (k : C →ₐ[F] D) (g : specialPoints F I B A) :
    map F I B C D k (map F I B A C f g)=map F I B A D (k.comp f) g := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

end Feit.MatrixSubalgebraSpecialFunctorR7
