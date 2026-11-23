import Feit.SkewLeviAmbientCompatibility

/-! The literal skew endomorphism has the claimed full-product power. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data

open SkewFixedPoints CyclicQuotientActionExtension SkewLeviActionRotation

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

theorem diagonalPsi_iterate (n : ℕ) (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    D.diagonalPsi^[n] x i = D.ψ^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (D.diagonalPsi x)

theorem rotation_pow_iterate (n : ℕ) (x : Fin (r + 1) → X) :
    (rotation r D.sigma ^ n) x = (rotation r D.sigma)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih (rotation r D.sigma x)

/-- Rotate away each skew step to obtain the literal diagonal psi iterate. -/
theorem rotation_skewF_iterate (n : ℕ) (x : Fin (r + 1) → X) :
    (rotation r D.sigma ^ n) ((skewF r D.sigma D.ψ)^[n] x) =
      D.diagonalPsi^[n] x := by
  have hc : Function.Commute (rotation r D.sigma) D.diagonalPsi :=
    fun y => (D.diagonalPsi_rotation y).symm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply' (skewF r D.sigma D.ψ)]
    change (rotation r D.sigma ^ n)
      (rotation r D.sigma (skewF r D.sigma D.ψ ((skewF r D.sigma D.ψ)^[n] x))) = _
    rw [D.rotation_skewF]
    have hn := (hc.iterate_left n) ((skewF r D.sigma D.ψ)^[n] x)
    simp only [← D.rotation_pow_iterate] at hn
    rw [hn, ih, Function.iterate_succ_apply' D.diagonalPsi]

/-- On all tuples, skew F to the quotient order is exactly diagonal F.
This is a group-endomorphism identity, without a Steinberg conclusion. -/
theorem skewF_power (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    (skewF r D.sigma D.ψ)^[r + 1] x i = D.F (x i) := by
  apply D.sigma.injective
  have h := congrFun (D.rotation_skewF_iterate (r + 1) x) i
  rw [rotation_power, D.diagonalPsi_iterate, D.power] at h
  exact h

end Feit.SkewFixedPointAction.Data
