import Feit.AssociatedProjective
import Feit.CliffordHom
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The constructed associated matrices are an actual Clifford extension

Convert the upper ordinary normal restriction and the associated projective
matrix units to linear operators on the coordinate space. The normalized
factor, normal restriction, and multiplication identities are those already
proved for AssociatedProjective; no covariance or Clifford consequence is
supplied as an additional hypothesis.
-/

namespace Feit.AssociatedProjective.ScalarRepresentation

open Feit.CommonLift

noncomputable section

variable {V Ω K ι : Type*} [Group V] [Group Ω] [Field K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
variable (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)

/-- The actual ordinary representation on the embedded normal subgroup. -/
def normalRepresentation : Representation K N (ι → K) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)).toMonoidHom.comp
    ((Units.coeHom (Matrix ι ι K)).comp (R.representation.comp D.embed))

omit [Nonempty ι] in
@[simp] theorem normalRepresentation_apply (n : N) :
    R.normalRepresentation D n = Matrix.toLinAlgEquiv' (R.representation (D.embed n) : Matrix ι ι K) :=
  rfl

/-- The genuine associated projective matrices as invertible linear operators. -/
def projectiveEquiv (v : V) : (ι → K) ≃ₗ[K] (ι → K) :=
  (Matrix.GeneralLinearGroup.toLin (R.projective D v)).toLinearEquiv

omit [Nonempty ι] in
@[simp] theorem projectiveEquiv_apply (v : V) (x : ι → K) :
    R.projectiveEquiv D v x =
      Matrix.toLinAlgEquiv' (R.projective D v : Matrix ι ι K) x := rfl

/-- All inputs of the inverse multiplicity-space construction come from the
already constructed common lift and its actual matrices. -/
def cliffordExtension : Feit.CliffordHom.Extension N (R.normalRepresentation D) where
  projective := R.projectiveEquiv D
  factor := R.factor D
  normalized := R.factor_isNormalized D
  mul := by
    intro v w x
    have hm := R.hasMatrixFactor D v w
    have hl := congrArg
      (Matrix.toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] Module.End K (ι → K)) hm
    simp only [map_mul, map_smul] at hl
    exact LinearMap.congr_fun hl x
  normal := by
    intro n x
    change Matrix.toLinAlgEquiv' (R.projective D (n : V) : Matrix ι ι K) x = _
    rw [R.projective_normal]
    rfl

end
end Feit.AssociatedProjective.ScalarRepresentation
