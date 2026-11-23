import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Scalar crossed cocycles with an invertible displacement

This proves the primary-component calculation in the proof of
`exc:canonical-cyclic-extension` (round08, odd_extensions.tex). The ring may
be Z/(ell^b), so the argument uses a unit rather than division in a field.
It does not assert existence of character extensions or the Galois element
whose displacement is invertible; those are separate source obligations.
-/

namespace Feit.ScalarCocycle

variable {Γ R : Type*} [CommGroup Γ] [CommRing R]
  (u : Γ →* Rˣ)

/-- The literal crossed-cocycle identity for the scalar action u. -/
def IsCocycle (a : Γ → R) : Prop :=
  ∀ σ τ, a (σ * τ) = a σ + (u σ : R) * a τ

theorem coboundary_isCocycle (c : R) :
    IsCocycle u (fun σ => ((u σ : R) - 1) * c) := by
  intro σ τ
  simp only [map_mul, Units.val_mul]
  ring

theorem displacement_identity (a : Γ → R) (ha : IsCocycle u a) (δ σ : Γ) :
    ((u δ : R) - 1) * a σ = ((u σ : R) - 1) * a δ := by
  have h : a δ + (u δ : R) * a σ = a σ + (u σ : R) * a δ := by
    rw [← ha δ σ, ← ha σ δ, mul_comm δ σ]
  calc
    ((u δ : R) - 1) * a σ = (a δ + (u δ : R) * a σ) - a δ - a σ := by ring
    _ = (a σ + (u σ : R) * a δ) - a δ - a σ := by rw [h]
    _ = ((u σ : R) - 1) * a δ := by ring

/-- One invertible scalar displacement forces the entire crossed cocycle
to be a coboundary, with a single constant chosen before sigma. -/
theorem exists_unique_coboundary (a : Γ → R) (ha : IsCocycle u a)
    (δ : Γ) (hδ : IsUnit ((u δ : R) - 1)) :
    ∃! c : R, ∀ σ, a σ = ((u σ : R) - 1) * c := by
  obtain ⟨v, hv⟩ := hδ
  let c : R := (v⁻¹ : Rˣ) * a δ
  have hcδ : ((u δ : R) - 1) * c = a δ := by
    rw [← hv]
    simp [c, ← mul_assoc]
  have hunit : IsUnit ((u δ : R) - 1) := ⟨v, hv⟩
  have hc : ∀ σ, a σ = ((u σ : R) - 1) * c := by
    intro σ
    apply hunit.mul_left_cancel
    calc
      ((u δ : R) - 1) * a σ = ((u σ : R) - 1) * a δ :=
        displacement_identity u a ha δ σ
      _ = ((u σ : R) - 1) * (((u δ : R) - 1) * c) := by rw [hcδ]
      _ = ((u δ : R) - 1) * (((u σ : R) - 1) * c) := by ring
  refine ⟨c, hc, ?_⟩
  intro b hb
  exact hunit.mul_left_cancel ((hb δ).symm.trans (hc δ))

end Feit.ScalarCocycle
