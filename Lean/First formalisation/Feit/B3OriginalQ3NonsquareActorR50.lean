import Feit.B3HyperbolicSpinorR45
import Feit.B3OriginalPairedDualityR44
import Feit.B3EighthRootNormR45

/-! For the original q=3 modulo4 branch choose the nonsquare d0=-1.
It lies in the prime field and its literal hyperbolic scaling is fixed by
every coefficient automorphism. Reuse the actual reflection/spinor calculation
and derive the quotient conjugation commutation. The original same-plane
embedding, natural Omega identification and Spin lift remain explicit; there
is no new classical-group recognition or nonsquare-extension theory here. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3OriginalQ3NonsquareActorR50
open Matrix OddOrthogonalSpinorTorusR34

variable {F : Type*} [Field F] [Finite F]

theorem q3_parameters (p f : ℕ) (hp : Odd p) (hq : (p ^ f) % 4 = 3) :
    p % 4 = 3 ∧ Odd f := by
  constructor
  · have hp2 := Nat.odd_iff.mp hp
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h | h
    · rw [Nat.pow_mod, h, one_pow] at hq
      norm_num at hq
    · exact h
  · rcases Nat.even_or_odd f with hf | hf
    · obtain ⟨m, rfl⟩ := hf
      rw [pow_add, Nat.mul_mod] at hq
      have hlt : (p ^ m) % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize (p ^ m) % 4 = x at hq hlt
      interval_cases x <;> norm_num at hq
    · exact hf

theorem negative_class_ne_one (q : ℕ) (hcard : Nat.card F = q)
    (hq : q % 4 = 3) (hodd : (-1 : F) ≠ 1) :
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range (-1) ≠ 1 := by
  intro he
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (-1 : Fˣ)).mp he
  change a ^ 2 = -1 at ha
  have hpower : a ^ (q - 1) = 1 := by
    have h := pow_card_eq_one' (x := a)
    simpa only [Nat.card_units, hcard] using h
  have hn : q - 1 = 2 * (2 * (q / 4) + 1) := by omega
  have hneg : (-1 : Fˣ) ^ (2 * (q / 4) + 1) = -1 := by
    rw [pow_add, pow_one, pow_mul]
    simp
  rw [hn, pow_mul, ha, hneg] at hpower
  exact hodd (congrArg (fun b : Fˣ => (b : F)) hpower)

theorem original_scaling_not_in_kernel
    {P D : Type*} [Group P] [Group D]
    (matrix : P →* GL (Fin 2) F) (hmatrix : Function.Injective matrix)
    (reflection scaling : Fˣ → P)
    (hreflection : ∀ a, (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F) =
      !![0, -((a⁻¹ : Fˣ) : F); -(a : F), 0])
    (hscaling : ∀ a, (matrix (scaling a) : Matrix (Fin 2) (Fin 2) F) =
      !![(a : F), 0; 0, ((a⁻¹ : Fˣ) : F)])
    (plane : P →* D) (theta : D →* SquareClasses F)
    (hreflectionNorm : ∀ a, theta (plane (reflection a)) =
      QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range a)
    (q : ℕ) (hcard : Nat.card F = q) (hq : q % 4 = 3)
    (hodd : (-1 : F) ≠ 1) :
    plane (scaling (-1)) ∉ theta.ker := by
  intro hmem
  have he : theta (plane (scaling (-1))) = 1 := hmem
  rw [B3HyperbolicSpinorR45.scaling_spinor matrix hmatrix reflection scaling
    hreflection hscaling plane theta hreflectionNorm] at he
  exact negative_class_ne_one q hcard hq hodd he

def negativeHyperbolic : Matrix (Fin 7) (Fin 7) F :=
  Matrix.diagonal (fun i => if i = 0 ∨ i = 6 then -1 else 1)

theorem original_actor_commutes
    {D : Type*} [Group D] (matrix : D →* GL (Fin 7) F)
    (hmatrix : Function.Injective matrix) (coefficient : F ≃+* F)
    (phiD : MulAut D)
    (hfield : ∀ x i j, (matrix (phiD x) : Matrix (Fin 7) (Fin 7) F) i j =
      coefficient ((matrix x : Matrix (Fin 7) (Fin 7) F) i j))
    (g : D) (hg : (matrix g : Matrix (Fin 7) (Fin 7) F) = negativeHyperbolic)
    (S : Subgroup D) [S.Normal] (phiS : MulAut S)
    (hrestriction : ∀ s : S, (phiS s : D) = phiD s) :
    Commute (MulAut.conjNormal g : MulAut S) phiS := by
  have hfixed : phiD g = g := by
    apply hmatrix
    apply Units.ext
    ext i j
    rw [hfield, hg]
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0 ∨ i = 6 <;>
        simp [negativeHyperbolic, Matrix.diagonal_apply, hi]
    · simp [negativeHyperbolic, Matrix.diagonal_apply, hij]
  apply MulEquiv.ext
  intro s
  apply Subtype.ext
  change g * (phiS s : D) * g⁻¹ =
    (phiS (MulAut.conjNormal g s) : D)
  rw [hrestriction, hrestriction]
  change g * phiD (s : D) * g⁻¹ = phiD (g * (s : D) * g⁻¹)
  rw [map_mul, map_mul, map_inv, hfixed]

set_option pp.maxSteps 20000 in
#check original_scaling_not_in_kernel
set_option pp.maxSteps 20000 in
#check original_actor_commutes
end Feit.B3OriginalQ3NonsquareActorR50
