import Feit.AssociatedProjective

/-!
# The conjugation cochain in the normal-base reduction

For an actual automorphism of V fixing N pointwise and preserving its action
on N, compare the common lifts before and after that automorphism. Their
ratio lies in the action kernel. Its scalar descends to V/N and gives the
literal projective matrix identity in round-08 `red:normal-base`.
-/

namespace Feit.CommonLiftConjugation

open Feit.CommonLift Feit.AssociatedProjective

noncomputable section

variable {V Ω K ι : Type*} [Group V] [Group Ω] [Field K]
variable [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}
variable (D : Data N U H) (R : ScalarRepresentation (K := K) (ι := ι) D)
variable (τ : MulAut V)
variable (hτ : ∀ v : V, D.actionV (τ v) = D.actionV v)
variable (hN : ∀ n : N, τ (n : V) = (n : V))

/-- The two lifts have the same action, so their ratio is a kernel element. -/
def displacement (v : V) : D.actionOmega.ker :=
  ⟨D.lift (τ v) * (D.lift v)⁻¹, by
    change D.actionOmega (D.lift (τ v) * (D.lift v)⁻¹) = 1
    rw [map_mul, map_inv, D.lift_action, D.lift_action, hτ, mul_inv_cancel]⟩

def rawCochain (v : V) : Kˣ := R.scalarCharacter (displacement D τ hτ v)

include hN

/-- Multiplication by N conjugates the displacement, because τ fixes N pointwise. -/
theorem displacement_mul_left (n : N) (v : V) :
    displacement D τ hτ ((n : V) * v) =
      conjugateKernel D (D.embed n) (displacement D τ hτ v) := by
  apply Subtype.ext
  change D.lift (τ ((n : V) * v)) * (D.lift ((n : V) * v))⁻¹ =
    D.embed n * (D.lift (τ v) * (D.lift v)⁻¹) * (D.embed n)⁻¹
  rw [map_mul, hN, D.lift_mul_left, D.lift_mul_left, mul_inv_rev]
  simp only [mul_assoc]

theorem rawCochain_mul_left (n : N) (v : V) :
    rawCochain D R τ hτ ((n : V) * v) = rawCochain D R τ hτ v := by
  unfold rawCochain
  rw [displacement_mul_left D τ hτ hN]
  exact R.scalarCharacter_conjugate D (D.embed n) (displacement D τ hτ v)

/-- The common conjugation scalar, as a function on the genuine quotient. -/
def cochain (q : V ⧸ N) : Kˣ :=
  rawCochain D R τ hτ (representative N U D.cover q : V)

theorem rawCochain_eq_cochain (v : V) :
    rawCochain D R τ hτ v = cochain D R τ hτ (QuotientGroup.mk' N v) := by
  calc
    rawCochain D R τ hτ v = rawCochain D R τ hτ
        ((normalPart N U D.cover v : V) *
          (representative N U D.cover (QuotientGroup.mk' N v) : V)) := by
      rw [normalPart_factor]
    _ = _ := rawCochain_mul_left D R τ hτ hN _ _

omit hN [Nonempty ι] in
@[simp] theorem cochain_one : cochain D R τ hτ 1 = 1 := by
  have hd : displacement D τ hτ 1 = 1 := by
    apply Subtype.ext
    simp [displacement]
  simp [cochain, rawCochain, hd]

/-- The projective matrices have a literal conjugation return; no intertwiner
or character equality is assumed. -/
theorem projective_conjugation (v : V) :
    (R.projective D (τ v) : Matrix ι ι K) =
      (cochain D R τ hτ (QuotientGroup.mk' N v) : K) •
        (R.projective D v : Matrix ι ι K) := by
  have hu : R.representation (D.lift (τ v)) =
      R.representation (displacement D τ hτ v : Ω) * R.representation (D.lift v) := by
    change _ = R.representation (D.lift (τ v) * (D.lift v)⁻¹) * _
    rw [map_mul, map_inv]
    simp [mul_assoc]
  have hm := congrArg (fun a : (Matrix ι ι K)ˣ => (a : Matrix ι ι K)) hu
  simp only [Units.val_mul] at hm
  rw [R.scalar, Matrix.smul_mul, one_mul] at hm
  change (R.projective D (τ v) : Matrix ι ι K) =
    (rawCochain D R τ hτ v : K) • (R.projective D v : Matrix ι ι K) at hm
  rw [rawCochain_eq_cochain D R τ hτ hN] at hm
  exact hm

end
end Feit.CommonLiftConjugation
