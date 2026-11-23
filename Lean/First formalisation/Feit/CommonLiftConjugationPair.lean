import Feit.CommonLiftConjugation
import Feit.AssociatedProjectivePair

/-!
# The same conjugation cochain for the lower associated matrices

For compatible actual automorphisms of V and U, the lower ordinary
representation gives the upper conjugation cochain from the identical lift
displacement and scalar character. There is no independently chosen lower
cochain, projective return, or character-field assertion in the inputs.
-/

namespace Feit.CommonLiftConjugation

open Feit.CommonLift Feit.AssociatedProjective

noncomputable section

variable {V Ω K ι κ : Type*} [Group V] [Group Ω] [Field K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype κ] [DecidableEq κ]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
variable (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
variable (S : LowerScalarRepresentation (κ := κ) D R)
variable (τ : MulAut V)
variable (hτ : ∀ v : V, D.actionV (τ v) = D.actionV v)
variable (hN : ∀ n : N, τ (n : V) = (n : V))
variable (τU : MulAut U) (compatible : ∀ u : U, (τU u : V) = τ (u : V))

include hN compatible

/-- The lower matrices obey the same literal conjugation equation as the upper. -/
theorem lower_projective_conjugation (u : U) :
    (S.projective D R (τU u) : Matrix κ κ K) =
      (cochain D R τ hτ (QuotientGroup.mk' N (u : V)) : K) •
        (S.projective D R u : Matrix κ κ K) := by
  let d : H := lowerLift D (τU u) * (lowerLift D u)⁻¹
  have hd : (d : Ω) ∈ D.actionOmega.ker := by
    change D.actionOmega (D.lift (τU u : V) * (D.lift (u : V))⁻¹) = 1
    rw [compatible, map_mul, map_inv, D.lift_action, D.lift_action, hτ, mul_inv_cancel]
  have hdef : (⟨(d : Ω), hd⟩ : D.actionOmega.ker) =
      displacement D τ hτ (u : V) := by
    apply Subtype.ext
    change D.lift (τU u : V) * (D.lift (u : V))⁻¹ =
      D.lift (τ (u : V)) * (D.lift (u : V))⁻¹
    rw [compatible]
  have hu : S.representation (lowerLift D (τU u)) =
      S.representation d * S.representation (lowerLift D u) := by
    dsimp only [d]
    rw [map_mul, map_inv]
    simp [mul_assoc]
  have hm := congrArg (fun a : (Matrix κ κ K)ˣ => (a : Matrix κ κ K)) hu
  simp only [Units.val_mul] at hm
  rw [S.scalar d hd, Matrix.smul_mul, one_mul, hdef] at hm
  change (S.projective D R (τU u) : Matrix κ κ K) =
    (rawCochain D R τ hτ (u : V) : K) • (S.projective D R u : Matrix κ κ K) at hm
  rw [rawCochain_eq_cochain D R τ hτ hN] at hm
  exact hm

end
end Feit.CommonLiftConjugation
