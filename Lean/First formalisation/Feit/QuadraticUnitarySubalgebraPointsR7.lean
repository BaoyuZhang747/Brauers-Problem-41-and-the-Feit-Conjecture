import Feit.QuadraticUnitaryFunctorR7
import Feit.MatrixSubalgebraProjectionR7

/-! The actual lower unitary subgroup attached to a K-matrix subalgebra.
Both the matrix and its inverse lie in the scalar-extended algebra. Its
F-algebra maps and projection equations are derived, without any involution
stability, inverse-closure or geometric Levi hypothesis on the subalgebra. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraPointsR7
open QuadraticSplitUnitaryCoordinatesR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (E : Subalgebra K (Matrix I I K))
variable (A : Type*) [CommRing A] [Algebra F A]

/-- Literal preimage of the actual scalar-extended subalgebra unit group. -/
def points : Subgroup (unitary I F K hquad A) :=
  (MatrixSubalgebraUnitFunctorR7.points K (K ⊗[F] A) I E).comap
    (unitary I F K hquad A).subtype

theorem mem_points_iff (g : unitary I F K hquad A) :
    g ∈ points I F K hquad E A ↔
      g.val ∈ MatrixSubalgebraUnitFunctorR7.points K (K ⊗[F] A) I E := Iff.rfl

theorem mem_points_iff_projection (g : unitary I F K hquad A) :
    g ∈ points I F K hquad E A ↔
      MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A) g.val.val = g.val.val ∧
      MatrixSubalgebraProjectionR7.projection K I E (K ⊗[F] A) g.val.inv = g.val.inv :=
  MatrixSubalgebraProjectionR7.mem_points_iff_projection K I E (K ⊗[F] A) g.val

variable (B : Type*) [CommRing B] [Algebra F B]

/-- The same tensor coefficient map, with its genuine K-algebra structure. -/
def tensorMap (f : A →ₐ[F] B) : K ⊗[F] A →ₐ[K] K ⊗[F] B :=
  Algebra.TensorProduct.map (AlgHom.id K K) f

omit [Finite F] in
theorem tensorMap_restrict (f : A →ₐ[F] B) :
    (tensorMap F K A B f).restrictScalars F =
      Algebra.TensorProduct.map (AlgHom.id F K) f := rfl

theorem map_mem (f : A →ₐ[F] B) (g : unitary I F K hquad A)
    (hg : g ∈ points I F K hquad E A) :
    QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f g ∈ points I F K hquad E B :=
  MatrixSubalgebraUnitFunctorR7.points_map_mem K (K ⊗[F] A) I E (K ⊗[F] B)
    (tensorMap F K A B f) g.val hg

def map (f : A →ₐ[F] B) : points I F K hquad E A →* points I F K hquad E B where
  toFun g := ⟨QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f g.val,
    map_mem I F K hquad E A B f g.val g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g k := Subtype.ext (map_mul _ g.val k.val)

theorem map_val (f : A →ₐ[F] B) (g : points I F K hquad E A) :
    (map I F K hquad E A B f g).val =
      QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f g.val := rfl

theorem map_id (g : points I F K hquad E A) :
    map I F K hquad E A A (AlgHom.id F A) g = g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  ext i j
  change Algebra.TensorProduct.map (AlgHom.id F K) (AlgHom.id F A) (g.val.val.val i j) = _
  rw [Algebra.TensorProduct.map_id]
  rfl

variable (C : Type*) [CommRing C] [Algebra F C]

theorem map_comp (f : A →ₐ[F] B) (k : B →ₐ[F] C) (g : points I F K hquad E A) :
    map I F K hquad E B C k (map I F K hquad E A B f g) =
      map I F K hquad E A C (k.comp f) g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  ext i j
  change Algebra.TensorProduct.map (AlgHom.id F K) k
    (Algebra.TensorProduct.map (AlgHom.id F K) f (g.val.val.val i j)) =
      Algebra.TensorProduct.map (AlgHom.id F K) (k.comp f) (g.val.val.val i j)
  exact congrArg (fun q : K ⊗[F] A →ₐ[F] K ⊗[F] C => q (g.val.val.val i j))
    (Algebra.TensorProduct.map_comp (AlgHom.id F K) (AlgHom.id F K) k f).symm

end Feit.QuadraticUnitarySubalgebraPointsR7
