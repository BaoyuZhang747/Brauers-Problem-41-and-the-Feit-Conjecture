import Feit.MatrixSubalgebraBaseChangeR7
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Concrete matrix points of the unit functor of an actual scalar-extended
matrix subalgebra. Both the matrix and its inverse must lie in the actual
algebra image. The unit map is injective and natural in every test algebra.
No representability or inverse-closure premise is introduced. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraUnitFunctorR7
open Matrix MatrixSubalgebraBaseChangeR7

variable (F A I : Type*) [Field F] [CommRing A] [Algebra F A]
  [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

def unitMap : (A ⊗[F] B)ˣ →* GeneralLinearGroup I A :=
  Units.map (baseChange F A I B).toMonoidHom

theorem unitMap_val (u : (A ⊗[F] B)ˣ) :
    (unitMap F A I B u).val=baseChange F A I B u.val := rfl

theorem unitMap_inv (u : (A ⊗[F] B)ˣ) :
    (unitMap F A I B u).inv=baseChange F A I B u.inv := rfl

theorem unitMap_injective : Function.Injective (unitMap F A I B) :=
  Units.map_injective (baseChange_injective F A I B)

def points : Subgroup (GeneralLinearGroup I A) := (unitMap F A I B).range

theorem mem_points_iff_range (g : GeneralLinearGroup I A) :
    g∈points F A I B ↔
      g.val∈LinearMap.range (baseChange F A I B).toLinearMap ∧
        g.inv∈LinearMap.range (baseChange F A I B).toLinearMap := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨u.val,rfl⟩,⟨u.inv,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    change baseChange F A I B a=g.val at ha
    change baseChange F A I B b=g.inv at hb
    let u : (A ⊗[F] B)ˣ :=
      { val := a
        inv := b
        val_inv := by
          apply baseChange_injective F A I B
          rw [map_mul,ha,hb,map_one]
          exact g.val_inv
        inv_val := by
          apply baseChange_injective F A I B
          rw [map_mul,ha,hb,map_one]
          exact g.inv_val }
    exact ⟨u,Units.ext ha⟩

theorem mem_points_iff_span (g : GeneralLinearGroup I A) :
    g∈points F A I B ↔
      g.val∈Submodule.span A (Set.range (fun b : B => b.val.map (algebraMap F A))) ∧
      g.inv∈Submodule.span A (Set.range (fun b : B => b.val.map (algebraMap F A))) := by
  rw [mem_points_iff_range,range_eq_span]

variable (C : Type*) [CommRing C] [Algebra F C]

theorem unitMap_naturality (f : A →ₐ[F] C) (u : (A ⊗[F] B)ˣ) :
    Units.map f.mapMatrix.toMonoidHom (unitMap F A I B u)=
      unitMap F C I B (Units.map (Algebra.TensorProduct.map f (AlgHom.id F B)).toMonoidHom u) := by
  apply Units.ext
  exact naturality F A I B C f u.val

theorem points_map_mem (f : A →ₐ[F] C) (g : GeneralLinearGroup I A)
    (hg : g∈points F A I B) :
    Units.map f.mapMatrix.toMonoidHom g∈points F C I B := by
  obtain ⟨u,rfl⟩ := hg
  exact ⟨Units.map (Algebra.TensorProduct.map f (AlgHom.id F B)).toMonoidHom u,
    (unitMap_naturality F A I B C f u).symm⟩

def pointsMap (f : A →ₐ[F] C) : points F A I B →* points F C I B where
  toFun g := ⟨Units.map f.mapMatrix.toMonoidHom g.val,points_map_mem F A I B C f g.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem pointsMap_val (f : A →ₐ[F] C) (g : points F A I B) :
    (pointsMap F A I B C f g).val=Units.map f.mapMatrix.toMonoidHom g.val := rfl

theorem pointsMap_id (g : points F A I B) :
    pointsMap F A I B A (AlgHom.id F A) g=g := by
  apply Subtype.ext
  apply Units.ext
  rfl

theorem pointsMap_comp (D : Type*) [CommRing D] [Algebra F D]
    (f : A →ₐ[F] C) (k : C →ₐ[F] D) (g : points F A I B) :
    pointsMap F C I B D k (pointsMap F A I B C f g)=
      pointsMap F A I B D (k.comp f) g := by
  apply Subtype.ext
  apply Units.ext
  rfl

end Feit.MatrixSubalgebraUnitFunctorR7
