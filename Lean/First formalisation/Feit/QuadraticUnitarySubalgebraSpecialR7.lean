import Feit.QuadraticUnitarySubalgebraPointsR7

/-! Actual determinant-one lower unitary points, as the literal preimage
inside the ambient tensor SU group. Both matrix and inverse subalgebra
conditions remain inherited from the checked lower unitary group. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraSpecialR7
open QuadraticSplitUnitaryCoordinatesR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (E : Subalgebra K (Matrix I I K))
  (A : Type*) [CommRing A] [Algebra F A]

def points : Subgroup (special I F K hquad A) :=
  (QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A).comap
    (special I F K hquad A).subtype

def inclusion : points I F K hquad E A →*
    QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A where
  toFun g := ⟨g.val.val,g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inclusion_injective : Function.Injective (inclusion I F K hquad E A) := by
  intro g h he
  have hval : g.val.val=h.val.val :=
    congrArg (fun x : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A => x.val) he
  exact Subtype.ext (Subtype.ext hval)

def determinant : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A →* (K ⊗[F] A)ˣ :=
  Matrix.GeneralLinearGroup.det.comp ((unitary I F K hquad A).subtype.comp
    (QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A).subtype)

theorem inclusion_determinant (g : points I F K hquad E A) :
    determinant I F K hquad E A (inclusion I F K hquad E A g)=1 := g.val.property

theorem range_inclusion_iff (g : QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A) :
    g∈(inclusion I F K hquad E A).range ↔ determinant I F K hquad E A g=1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact inclusion_determinant I F K hquad E A x
  · intro hg
    exact ⟨⟨⟨g.val,hg⟩,g.property⟩,rfl⟩

variable (B : Type*) [CommRing B] [Algebra F B]

def map (f : A →ₐ[F] B) : points I F K hquad E A →* points I F K hquad E B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.specialMap I F K hquad F A B f g.val,
    QuadraticUnitarySubalgebraPointsR7.map_mem I F K hquad E A B f g.val.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem inclusion_map (f : A →ₐ[F] B) (g : points I F K hquad E A) :
    inclusion I F K hquad E B (map I F K hquad E A B f g)=
      QuadraticUnitarySubalgebraPointsR7.map I F K hquad E A B f
        (inclusion I F K hquad E A g) := rfl

theorem map_id (g : points I F K hquad E A) :
    map I F K hquad E A A (AlgHom.id F A) g=g := by
  apply inclusion_injective I F K hquad E A
  rw [inclusion_map]
  exact QuadraticUnitarySubalgebraPointsR7.map_id I F K hquad E A _

variable (C : Type*) [CommRing C] [Algebra F C]

theorem map_comp (f : A →ₐ[F] B) (k : B →ₐ[F] C) (g : points I F K hquad E A) :
    map I F K hquad E B C k (map I F K hquad E A B f g)=
      map I F K hquad E A C (k.comp f) g := by
  apply inclusion_injective I F K hquad E C
  rw [inclusion_map,inclusion_map,inclusion_map]
  exact QuadraticUnitarySubalgebraPointsR7.map_comp I F K hquad E A B C f k _

end Feit.QuadraticUnitarySubalgebraSpecialR7
