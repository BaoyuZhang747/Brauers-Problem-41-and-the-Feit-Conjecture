import Mathlib.Algebra.Torsor.Basic
import Feit.ScalarCocycle

/-!
# The coefficient cocycle of a genuine extension torsor

The scalar action is free and transitive through the actual `Torsor`
structure. A compatible coefficient action therefore determines a unique
displacement, whose crossed-cocycle law is proved. Its coboundary is exactly
the condition for one inverse twist to be fixed. This module supplies no
existence premise for ordinary character extensions.
-/

namespace Feit.ExtensionGaloisCocycle

variable {Γ L X : Type*} [CommGroup Γ] [CommGroup L] [Torsor L X]
  (u : Γ →* MulAut L) (v : Γ →* Equiv.Perm X)

/-- Literal compatibility of coefficient actions with twisting. -/
def Compatible : Prop := ∀ (σ : Γ) (b : L) (x : X),
  v σ (b • x) = u σ b • v σ x

/-- The unique quotient-line twist relating a coefficient conjugate to the
chosen extension. The point is retained, not replaced by numerical data. -/
def displacement (x : X) (σ : Γ) : L := v σ x /ₛ x

@[simp] theorem displacement_smul (x : X) (σ : Γ) :
    displacement v x σ • x = v σ x := sdiv_smul _ _

theorem displacement_cocycle (h : Compatible u v) (x : X) (σ τ : Γ) :
    displacement v x (σ * τ) = displacement v x σ * u σ (displacement v x τ) := by
  apply smul_right_cancel x
  rw [displacement_smul, mul_smul, smul_comm, displacement_smul,
    ← h, displacement_smul, map_mul]
  rfl

@[simp] theorem displacement_one (x : X) : displacement v x 1 = 1 := by
  simp [displacement]

theorem displacement_twist (h : Compatible u v) (x : X) (b : L) (σ : Γ) :
    displacement v (b • x) σ = u σ b * displacement v x σ * b⁻¹ := by
  change v σ (b • x) /ₛ (b • x) = _
  rw [h, sdiv_smul_eq_sdiv_div, smul_sdiv_assoc, div_eq_mul_inv]
  rfl

theorem fixed_iff_displacement_one (x : X) (σ : Γ) :
    v σ x = x ↔ displacement v x σ = 1 :=
  (sdiv_eq_one_iff_eq (p₁ := v σ x) (p₂ := x)).symm

/-- A single inverse twist is fixed by the entire coefficient group iff
the literal displacement is the corresponding coboundary. -/
theorem inverse_twist_fixed_iff (h : Compatible u v) (x : X) (b : L) :
    (∀ σ, v σ (b⁻¹ • x) = b⁻¹ • x) ↔
      ∀ σ, displacement v x σ = u σ b * b⁻¹ := by
  constructor
  · intro hf σ
    have h1 := (fixed_iff_displacement_one v (b⁻¹ • x) σ).mp (hf σ)
    rw [displacement_twist u v h, map_inv, inv_inv] at h1
    have hx := congrArg (fun z : L => u σ b * z * b⁻¹) h1
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, mul_inv_cancel, mul_one] using hx
  · intro hc σ
    apply (fixed_iff_displacement_one v (b⁻¹ • x) σ).mpr
    rw [displacement_twist u v h, map_inv, inv_inv, hc]
    simp

/-- The coefficient cocycle changes by the derived coboundary when its
origin extension is changed. -/
theorem displacement_change_origin (h : Compatible u v) (x y : X) (σ : Γ) :
    displacement v y σ = u σ (y /ₛ x) * displacement v x σ * (y /ₛ x)⁻¹ := by
  simpa only [sdiv_smul] using displacement_twist u v h x (y /ₛ x) σ

section ScalarCoordinates

variable {R : Type*} [CommRing R]
  (e : L ≃* Multiplicative R) (w : Γ →* Rˣ)

/-- The actual torsor displacement in additive scalar coordinates. -/
def scalarDisplacement (x : X) (σ : Γ) : R := (e (displacement v x σ)).toAdd

theorem scalarDisplacement_cocycle
    (h : Compatible u v)
    (he : ∀ (σ : Γ) (b : L), (e (u σ b)).toAdd = (w σ : R) * (e b).toAdd)
    (x : X) : ScalarCocycle.IsCocycle w (scalarDisplacement v e x) := by
  intro σ τ
  change (e (displacement v x (σ * τ))).toAdd = _
  rw [displacement_cocycle u v h, map_mul]
  change (e (displacement v x σ)).toAdd + (e (u σ (displacement v x τ))).toAdd = _
  rw [he]
  rfl

theorem inverse_twist_fixed_of_scalar_coboundary
    (h : Compatible u v)
    (he : ∀ (σ : Γ) (b : L), (e (u σ b)).toAdd = (w σ : R) * (e b).toAdd)
    (x : X) (c : R)
    (hc : ∀ σ, scalarDisplacement v e x σ = ((w σ : R) - 1) * c) :
    ∀ σ, v σ ((e.symm (Multiplicative.ofAdd c))⁻¹ • x) =
      (e.symm (Multiplicative.ofAdd c))⁻¹ • x := by
  apply (inverse_twist_fixed_iff u v h x _).mpr
  intro σ
  apply e.injective
  rw [map_mul, map_inv]
  change scalarDisplacement v e x σ =
    (e (u σ (e.symm (Multiplicative.ofAdd c)))).toAdd +
      -(e (e.symm (Multiplicative.ofAdd c))).toAdd
  rw [he, e.apply_symm_apply, hc]
  change ((w σ : R) - 1) * c = (w σ : R) * c + -c
  ring

end ScalarCoordinates
end Feit.ExtensionGaloisCocycle
