import Feit.CommonLift
import Feit.ProjectiveTensor

/-!
# Associated projective matrices from the constructed common lift

Source: pinned round-08 final-release-e `parts/reduction.tex`, lines 94–112.
An actual matrix-unit representation R of the upper group is scalar on the
action kernel, with scalar character λ. We construct P(v) = R(x(v)), prove
λ-conjugation invariance from the scalar matrices, and derive its factor set.
The factor descends to the genuine quotient V/N using both equivariance
identities of the constructed common lift. No projective multiplication law,
cocycle identity, quotient descent, or character correspondence is an input.
-/

namespace Feit.AssociatedProjective

open Feit.CommonLift Feit.ProjectiveCochains Feit.ProjectiveIntertwiners

noncomputable section

variable {V Ω K ι : Type*} [Group V] [Group Ω] [Field K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- Conjugation stays in the kernel of the actual action homomorphism. -/
def conjugateKernel (D : Data N U H) (ω : Ω) (d : D.actionOmega.ker) :
    D.actionOmega.ker :=
  ⟨ω * (d : Ω) * ω⁻¹, by
    change D.actionOmega (ω * (d : Ω) * ω⁻¹) = 1
    have hd : D.actionOmega (d : Ω) = 1 := d.property
    simp [map_mul, hd]⟩

/-- This is an ordinary representation by invertible matrices, scalar on the
action kernel. Invariance of its scalar character is deliberately not a field. -/
structure ScalarRepresentation (D : Data N U H) where
  representation : Ω →* (Matrix ι ι K)ˣ
  scalarCharacter : D.actionOmega.ker →* Kˣ
  scalar : ∀ d : D.actionOmega.ker,
    (representation (d : Ω) : Matrix ι ι K) =
      (scalarCharacter d : K) • (1 : Matrix ι ι K)

namespace ScalarRepresentation

variable (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)

/-- Nonzero matrix dimension detects scalars and forces λ-conjugation invariance. -/
theorem scalarCharacter_conjugate (ω : Ω) (d : D.actionOmega.ker) :
    R.scalarCharacter (conjugateKernel D ω d) = R.scalarCharacter d := by
  have hm : (R.scalarCharacter (conjugateKernel D ω d) : K) •
      (1 : Matrix ι ι K) = (R.scalarCharacter d : K) • (1 : Matrix ι ι K) := by
    rw [← R.scalar]
    change (R.representation (ω * (d : Ω) * ω⁻¹) : Matrix ι ι K) = _
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, R.scalar,
      Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
  apply Units.ext
  exact scalar_eq_of_smul_unit_eq (1 : (Matrix ι ι K)ˣ) hm

/-- The common lift's actual multiplicative defect, as a kernel element. -/
def defect (v w : V) : D.actionOmega.ker :=
  ⟨D.lift v * D.lift w * (D.lift (v * w))⁻¹, D.lift_defect_mem_kernel v w⟩

/-- The scalar of the actual multiplicative defect. -/
def rawFactor (v w : V) : Kˣ := R.scalarCharacter (defect D v w)

/-- The associated projective matrices; no multiplication law is assumed. -/
def projective (v : V) : (Matrix ι ι K)ˣ := R.representation (D.lift v)

omit [Nonempty ι] in
@[simp] theorem projective_one : R.projective D 1 = 1 := by
  simp [projective]

omit [Nonempty ι] in
/-- The scalar multiplication law follows from the ordinary representation. -/
theorem hasMatrixFactor_raw :
    HasMatrixFactor (R.rawFactor D)
      (fun v => (R.projective D v : Matrix ι ι K)) := by
  intro v w
  have hu : R.representation (D.lift v) * R.representation (D.lift w) =
      R.representation (defect D v w : Ω) * R.representation (D.lift (v * w)) := by
    change _ = R.representation (D.lift v * D.lift w * (D.lift (v * w))⁻¹) * _
    rw [map_mul, map_mul, map_inv]
    simp [mul_assoc]
  have hm := congrArg (fun a : (Matrix ι ι K)ˣ => (a : Matrix ι ι K)) hu
  simp only [Units.val_mul] at hm
  rw [R.scalar, Matrix.smul_mul, one_mul] at hm
  exact hm

omit [Nonempty ι] in
/-- The associated matrices restrict to the given ordinary representation on N. -/
@[simp] theorem projective_normal (n : N) :
    R.projective D (n : V) = R.representation (D.embed n) := by
  simp [projective]

/-- Changing the first argument by N conjugates the kernel defect. -/
theorem defect_mul_left (n : N) (v w : V) :
    defect D ((n : V) * v) w =
      conjugateKernel D (D.embed n) (defect D v w) := by
  apply Subtype.ext
  change D.lift ((n : V) * v) * D.lift w *
      (D.lift (((n : V) * v) * w))⁻¹ =
    D.embed n * (D.lift v * D.lift w * (D.lift (v * w))⁻¹) * (D.embed n)⁻¹
  rw [D.lift_mul_left, mul_assoc (n : V) v w, D.lift_mul_left, mul_inv_rev]
  simp only [mul_assoc]

theorem rawFactor_mul_left (n : N) (v w : V) :
    R.rawFactor D ((n : V) * v) w = R.rawFactor D v w := by
  unfold rawFactor
  rw [defect_mul_left]
  exact R.scalarCharacter_conjugate D (D.embed n) (defect D v w)

/-- Right equivariance moves a normal element from the second argument. -/
theorem defect_move_normal (v : V) (n : N) (w : V) :
    defect D v ((n : V) * w) = defect D (v * (n : V)) w := by
  apply Subtype.ext
  change D.lift v * D.lift ((n : V) * w) * (D.lift (v * ((n : V) * w)))⁻¹ =
    D.lift (v * (n : V)) * D.lift w * (D.lift ((v * (n : V)) * w))⁻¹
  rw [D.lift_mul_left, D.lift_mul_right]
  simp only [mul_assoc]

theorem rawFactor_mul_second (v : V) (n : N) (w : V) :
    R.rawFactor D v ((n : V) * w) = R.rawFactor D v w := by
  change R.scalarCharacter (defect D v ((n : V) * w)) = _
  rw [defect_move_normal]
  have hvn : v * (n : V) = (D.actionV v n : V) * v := by
    rw [D.conjugationV]
    simp [mul_assoc]
  rw [hvn]
  exact R.rawFactor_mul_left D (D.actionV v n) v w

/-- The factor on the genuine quotient, defined using the proved transversal. -/
def factor (q r : V ⧸ N) : Kˣ :=
  R.rawFactor D (representative N U D.cover q : V) (representative N U D.cover r : V)

/-- The scalar factor depends only on the two normal-subgroup cosets. -/
theorem rawFactor_eq_factor (v w : V) :
    R.rawFactor D v w = R.factor D (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) := by
  calc
    R.rawFactor D v w = R.rawFactor D
        ((normalPart N U D.cover v : V) *
          (representative N U D.cover (QuotientGroup.mk' N v) : V))
        ((normalPart N U D.cover w : V) *
          (representative N U D.cover (QuotientGroup.mk' N w) : V)) := by
      rw [normalPart_factor, normalPart_factor]
    _ = _ := by rw [R.rawFactor_mul_left, R.rawFactor_mul_second]; rfl

/-- Associated matrices on V have the inflation of the quotient factor. -/
theorem hasMatrixFactor :
    HasMatrixFactor
      (fun v w => R.factor D (QuotientGroup.mk' N v) (QuotientGroup.mk' N w))
      (fun v => (R.projective D v : Matrix ι ι K)) := by
  intro v w
  change (R.projective D v : Matrix ι ι K) * (R.projective D w : Matrix ι ι K) =
    (R.factor D (QuotientGroup.mk' N v) (QuotientGroup.mk' N w) : K) •
      (R.projective D (v * w) : Matrix ι ι K)
  rw [← R.rawFactor_eq_factor D v w]
  exact R.hasMatrixFactor_raw D v w

/-- Associativity of the constructed matrices forces a quotient two-cocycle. -/
theorem factor_isTwoCocycle : IsTwoCocycle (R.factor D) := by
  apply Feit.ProjectiveTensor.isTwoCocycle_of_comap (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  exact Feit.ProjectiveTensor.isTwoCocycle_of_matrix_factor _ _ (R.hasMatrixFactor D)

/-- The constructed quotient factor is normalized at both identity entries. -/
theorem factor_isNormalized : IsNormalized (R.factor D) := by
  apply Feit.ProjectiveTensor.isNormalized_of_comap (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N)
  exact Feit.ProjectiveTensor.isNormalized_of_matrix_factor _ _
    (R.hasMatrixFactor D) (R.projective_one D)

end ScalarRepresentation
end
end Feit.AssociatedProjective
