import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # A nonzero Fourier projection gives an actual value

This is the finite-sum argument in conductor-width Lemma 2.1. Linear
independence guarantees an actual point where the projection is nonzero.
The coefficient character is held fixed when the sum is reindexed.
-/

noncomputable section
namespace Feit.ConductorWidthTrace

open scoped BigOperators

variable {Γ X : Type*} [Group Γ] [Finite Γ]

/-- A linearly independent orbit has a value whose stabilizer is contained
in the kernel of any selected complex linear character of the acting group.
The compatibility condition is precisely evaluation of a right orbit product
at a point whose value the second group element fixes. -/
theorem exists_point_stabilizer_le_kernel (f : Γ → X → ℂ)
    (hlin : LinearIndependent ℂ f)
    (hfix : ∀ (x : X) (σ τ : Γ), f τ x = f 1 x → f (σ * τ) x = f σ x)
    (η : Γ →* ℂˣ) :
    ∃ x : X, ∀ τ : Γ, f τ x = f 1 x → η τ = 1 := by
  classical
  let : Fintype Γ := Fintype.ofFinite Γ
  let a : Γ → ℂ := fun σ => (η σ : ℂ)⁻¹
  have hn : ∃ x : X, (∑ σ : Γ, a σ * f σ x) ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hzero : ∑ σ : Γ, a σ • f σ = 0 := by
      funext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hn x
    have ha := (Fintype.linearIndependent_iff.mp hlin) a hzero 1
    simpa [a] using ha
  obtain ⟨x, hx⟩ := hn
  refine ⟨x, ?_⟩
  intro τ hτ
  have hreindex : (∑ σ : Γ, a (σ * τ) * f (σ * τ) x) =
      ∑ σ : Γ, a σ * f σ x :=
    Equiv.sum_comp (Equiv.mulRight τ) (fun σ => a σ * f σ x)
  have hp : (∑ σ : Γ, a σ * f σ x) =
      (η τ : ℂ)⁻¹ * ∑ σ : Γ, a σ * f σ x := by
    calc
      _ = ∑ σ : Γ, a (σ * τ) * f (σ * τ) x := hreindex.symm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        rw [hfix x σ τ hτ]
        dsimp only [a]
        rw [map_mul, Units.val_mul, mul_inv]
        ring
  have hη : (η τ : ℂ)⁻¹ = 1 := by
    apply mul_right_cancel₀ hx
    simpa only [one_mul] using hp.symm
  apply Units.val_injective
  simpa only [inv_eq_one, Units.val_one] using hη

end Feit.ConductorWidthTrace
