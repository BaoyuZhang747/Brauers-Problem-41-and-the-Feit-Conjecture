import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Commute.Basic

/-! The literal correction on the selected representation carrier. An actual
acting algebra maps into its self-intertwiners; its unit B is therefore a unit
on this carrier. No unit on a larger induced space or constituent extension is
assumed. The coefficient return retains the original semilinear map and scalar. -/

noncomputable section
namespace Feit.HeckeBlockCorrectionR14

variable {K G V A : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Semiring A] [Algebra K A] (ρ : Representation K G V)
  (α : A →ₐ[K] Representation.IntertwiningMap ρ ρ)

/-- The actual acting algebra on the selected carrier. -/
def actionMap : A →ₐ[K] Module.End K V where
  toFun a := (α a).toLinearMap
  map_zero' := by change (α 0).toLinearMap = 0; rw [map_zero]; rfl
  map_one' := by change (α 1).toLinearMap = 1; rw [map_one]; rfl
  map_add' a b := by change (α (a + b)).toLinearMap = _; rw [map_add]; rfl
  map_mul' a b := by change (α (a * b)).toLinearMap = _; rw [map_mul]; rfl
  commutes' k := by
    change (α (algebraMap K A k)).toLinearMap = _
    rw [AlgHom.commutes]
    rfl

def actingUnit (B : Aˣ) : (Module.End K V)ˣ :=
  Units.map (actionMap ρ α).toMonoidHom B

theorem actingUnit_val (B : Aˣ) :
    (actingUnit ρ α B : Module.End K V) = actionMap ρ α (B : A) := rfl

/-- The same prescribed D and B, without a scalar-root or intertwiner choice. -/
def corrected (D : (Module.End K V)ˣ) (B : Aˣ) : (Module.End K V)ˣ :=
  D * (actingUnit ρ α B)⁻¹

theorem corrected_apply (D : (Module.End K V)ˣ) (B : Aˣ) (x : V) :
    (corrected ρ α D B : Module.End K V) x =
      (D : Module.End K V) ((↑(actingUnit ρ α B)⁻¹ : Module.End K V) x) := rfl

section InnerAction
variable (D : (Module.End K V)ˣ) (B : Aˣ)
  (hinner : ∀ a : A,
    (D : Module.End K V) * actionMap ρ α a * ↑D⁻¹ =
      (actingUnit ρ α B : Module.End K V) * actionMap ρ α a *
        ↑(actingUnit ρ α B)⁻¹)
include hinner

/-- Equality of the two algebra actions already forces D to fix B. -/
theorem acting_fixed : D * actingUnit ρ α B * D⁻¹ = actingUnit ρ α B := by
  apply Units.ext
  have h := hinner (B : A)
  change (D : Module.End K V) * ↑(actingUnit ρ α B) * ↑D⁻¹ =
    ↑(actingUnit ρ α B) * ↑(actingUnit ρ α B) * ↑(actingUnit ρ α B)⁻¹ at h
  simpa only [Units.val_mul, mul_assoc, Units.mul_inv, mul_one] using h

theorem acting_commute : Commute D (actingUnit ρ α B) := by
  have h := congrArg (fun z => z * D) (acting_fixed ρ α D B hinner)
  change D * actingUnit ρ α B = actingUnit ρ α B * D
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

theorem corrected_commutes (a : A) :
    Commute (corrected ρ α D B : Module.End K V) (actionMap ρ α a) := by
  have hc : corrected ρ α D B = (actingUnit ρ α B)⁻¹ * D :=
    (acting_commute ρ α D B hinner).inv_right.eq
  have h := congrArg (fun f : Module.End K V =>
    (↑(actingUnit ρ α B)⁻¹ : Module.End K V) * f * ↑D) (hinner a)
  change (corrected ρ α D B : Module.End K V) * actionMap ρ α a =
    actionMap ρ α a * (corrected ρ α D B : Module.End K V)
  rw [hc]
  simpa only [Units.val_mul, mul_assoc, Units.inv_mul, Units.mul_inv,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, one_mul, mul_one] using h

theorem corrected_pow (r : ℕ) (hD : D ^ r = 1) (hB : B ^ r = 1) :
    corrected ρ α D B ^ r = 1 := by
  have hb : actingUnit ρ α B ^ r = 1 := by
    change (Units.map (actionMap ρ α).toMonoidHom B) ^ r = 1
    rw [← map_pow, hB, map_one]
  rw [corrected, (acting_commute ρ α D B hinner).inv_right.mul_pow,
    hD, inv_pow, hb, inv_one, one_mul]
end InnerAction

/-- Covariance is unchanged because B is an actual self-intertwiner. -/
theorem corrected_covariance (D : (Module.End K V)ˣ) (B : Aˣ) (φ : G →* G)
    (hD : ∀ g, (D : Module.End K V) * ρ g * ↑D⁻¹ = ρ (φ g)) (g : G) :
    (corrected ρ α D B : Module.End K V) * ρ g *
      ↑(corrected ρ α D B)⁻¹ = ρ (φ g) := by
  have hb : (↑(actingUnit ρ α B)⁻¹ : Module.End K V) * ρ g =
      ρ g * ↑(actingUnit ρ α B)⁻¹ := by
    change (α (↑B⁻¹ : A)).toLinearMap * ρ g =
      ρ g * (α (↑B⁻¹ : A)).toLinearMap
    exact (α (↑B⁻¹ : A)).isIntertwining' g
  change ((D : Module.End K V) * ↑(actingUnit ρ α B)⁻¹) * ρ g *
    (↑(actingUnit ρ α B) * ↑D⁻¹) = ρ (φ g)
  calc
    _ = (D : Module.End K V) *
        ((↑(actingUnit ρ α B)⁻¹ * ρ g) * ↑(actingUnit ρ α B)) * ↑D⁻¹ := by
      simp only [mul_assoc]
    _ = (D : Module.End K V) * ρ g * ↑D⁻¹ := by
      rw [hb]
      simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]
    _ = ρ (φ g) := hD g

theorem semilinear_inv_commutes (σ : K →+* K) (S : V →ₛₗ[σ] V) (B : Aˣ)
    (hB : ∀ x, S ((actingUnit ρ α B : Module.End K V) x) =
      (actingUnit ρ α B : Module.End K V) (S x)) (x : V) :
    S ((↑(actingUnit ρ α B)⁻¹ : Module.End K V) x) =
      (↑(actingUnit ρ α B)⁻¹ : Module.End K V) (S x) := by
  have h := congrArg (fun y => (↑(actingUnit ρ α B)⁻¹ : Module.End K V) y)
    (hB ((↑(actingUnit ρ α B)⁻¹ : Module.End K V) x))
  simpa only [← Module.End.mul_apply, Units.inv_mul, Units.mul_inv,
    Module.End.one_apply] using h.symm

/-- The literal semilinear return retains exactly the same scalar c. -/
theorem corrected_semilinear_return (D : (Module.End K V)ˣ) (B : Aˣ)
    (σ : K →+* K) (S : V →ₛₗ[σ] V) (c : K)
    (hD : ∀ x, S ((D : Module.End K V) x) = c • (D : Module.End K V) (S x))
    (hB : ∀ x, S ((actingUnit ρ α B : Module.End K V) x) =
      (actingUnit ρ α B : Module.End K V) (S x)) (x : V) :
    S ((corrected ρ α D B : Module.End K V) x) =
      c • (corrected ρ α D B : Module.End K V) (S x) := by
  rw [corrected_apply, hD, semilinear_inv_commutes ρ α σ S B hB,
    corrected_apply]

end Feit.HeckeBlockCorrectionR14
