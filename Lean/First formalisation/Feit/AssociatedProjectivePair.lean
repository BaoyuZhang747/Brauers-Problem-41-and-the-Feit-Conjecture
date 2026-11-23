import Feit.AssociatedProjective

/-!
# The lower associated representation and its common factor

Source: pinned round-08 final-release-e `parts/reduction.tex`, lines 106–112.
The common lift maps U into H. From an actual ordinary representation of H
with the same scalar character on the action kernel, we construct the lower
projective matrices and derive the upper factor set for them. Equality of
the factors and the projective multiplication law are not input fields.
-/

namespace Feit.AssociatedProjective

open Feit.CommonLift Feit.ProjectiveCochains

noncomputable section

variable {V Ω K ι κ : Type*} [Group V] [Group Ω] [Field K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype κ] [DecidableEq κ]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- The already constructed common lift, restricted to its proved lower target. -/
def lowerLift (D : Data N U H) (u : U) : H :=
  ⟨D.lift (u : V), D.lift_mem_lower u.property⟩

@[simp] theorem lowerLift_one (D : Data N U H) : lowerLift D 1 = 1 := by
  apply Subtype.ext
  exact D.lift_one

/-- Ordinary lower matrices with the same actual kernel scalar character. -/
structure LowerScalarRepresentation (D : Data N U H)
    (R : ScalarRepresentation (K := K) (ι := ι) D) where
  representation : H →* (Matrix κ κ K)ˣ
  scalar : ∀ (h : H) (hd : (h : Ω) ∈ D.actionOmega.ker),
    (representation h : Matrix κ κ K) =
      (R.scalarCharacter ⟨(h : Ω), hd⟩ : K) • (1 : Matrix κ κ K)

namespace LowerScalarRepresentation

variable (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
variable (S : LowerScalarRepresentation (κ := κ) D R)

/-- The lower projective matrices use the same x, now valued in H. -/
def projective (u : U) : (Matrix κ κ K)ˣ := S.representation (lowerLift D u)

omit [Nonempty ι] in
@[simp] theorem projective_one : S.projective D R 1 = 1 := by
  simp [projective]

/-- The lower ordinary representation yields the very same quotient factor. -/
theorem hasMatrixFactor :
    HasMatrixFactor
      (fun u v : U => R.factor D (QuotientGroup.mk' N (u : V))
        (QuotientGroup.mk' N (v : V)))
      (fun u => (S.projective D R u : Matrix κ κ K)) := by
  intro u v
  let d : H := lowerLift D u * lowerLift D v * (lowerLift D (u * v))⁻¹
  have hd : (d : Ω) ∈ D.actionOmega.ker :=
    D.lift_defect_mem_kernel (u : V) (v : V)
  have hu : S.representation (lowerLift D u) * S.representation (lowerLift D v) =
      S.representation d * S.representation (lowerLift D (u * v)) := by
    dsimp only [d]
    rw [map_mul, map_mul, map_inv]
    simp [mul_assoc]
  have hm := congrArg (fun a : (Matrix κ κ K)ˣ => (a : Matrix κ κ K)) hu
  simp only [Units.val_mul] at hm
  rw [S.scalar d hd, Matrix.smul_mul, one_mul] at hm
  change (S.projective D R u : Matrix κ κ K) * (S.projective D R v : Matrix κ κ K) =
    (R.factor D (QuotientGroup.mk' N (u : V)) (QuotientGroup.mk' N (v : V)) : K) •
      (S.projective D R (u * v) : Matrix κ κ K)
  rw [← R.rawFactor_eq_factor D (u : V) (v : V)]
  exact hm

omit [Nonempty ι] in
/-- On N intersect U the lower matrices restrict to the given representation. -/
theorem projective_normal (n : N) (hn : (n : V) ∈ U) :
    S.projective D R ⟨(n : V), hn⟩ =
      S.representation ⟨D.embed n, (D.lower_compat n).mp hn⟩ := by
  apply congrArg S.representation
  apply Subtype.ext
  exact D.lift_normal n

end LowerScalarRepresentation
end
end Feit.AssociatedProjective
