import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Units

/-! The pre-D step in e8_five.tex:73--85. The original J covariance and
power relation are explicit intermediate hypotheses. No gallery operator,
ambient irreducibility, or source extension is assumed to have been built. -/

noncomputable section
namespace Feit.RepresentationInnerTransportR14

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) (n : G) (J : (Module.End K V)ˣ)

/-- The literal correction by the same original group operator. -/
def corrected : (Module.End K V)ˣ := (ρ.asGroupHom n)⁻¹ * J

theorem corrected_apply (x : V) :
    (corrected ρ n J : Module.End K V) x = ρ n⁻¹ ((J : Module.End K V) x) := by
  change (↑(ρ.asGroupHom n)⁻¹ : Module.End K V) ((J : Module.End K V) x) = _
  rw [← map_inv, Representation.asGroupHom_apply]

/-- Fixing the actual representative supplies the commutation needed for powers. -/
theorem source_commute (φ : MulAut G) (hφ : φ n = n)
    (hJ : ∀ g, (J : Module.End K V) * ρ g * ↑J⁻¹ = ρ (n * φ g * n⁻¹)) :
    Commute J (ρ.asGroupHom n) := by
  have hc : Commute (J : Module.End K V) (ρ n) :=
    (J.commute_iff_mul_inv_cancel).mpr (by
      simpa only [hφ, mul_inv_cancel_right] using hJ n)
  apply Commute.units_of_val
  simpa only [Representation.asGroupHom_apply] using hc

theorem corrected_covariance (φ : MulAut G)
    (hJ : ∀ g, (J : Module.End K V) * ρ g * ↑J⁻¹ = ρ (n * φ g * n⁻¹))
    (g : G) :
    (corrected ρ n J : Module.End K V) * ρ g * ↑(corrected ρ n J)⁻¹ =
      ρ (φ g) := by
  have hj : J * ρ.asGroupHom g * J⁻¹ = ρ.asGroupHom (n * φ g * n⁻¹) := by
    apply Units.ext
    simpa only [Units.val_mul, Representation.asGroupHom_apply] using hJ g
  have h : corrected ρ n J * ρ.asGroupHom g * (corrected ρ n J)⁻¹ =
      ρ.asGroupHom (φ g) := by
    calc
      _ = (ρ.asGroupHom n)⁻¹ * (J * ρ.asGroupHom g * J⁻¹) * ρ.asGroupHom n := by
        simp only [corrected, mul_inv_rev, inv_inv, mul_assoc]
      _ = (ρ.asGroupHom n)⁻¹ * ρ.asGroupHom (n * φ g * n⁻¹) * ρ.asGroupHom n := by
        rw [hj]
      _ = ρ.asGroupHom (φ g) := by
        simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left,
          inv_mul_cancel, mul_one]
  have hv := congrArg (fun u : (Module.End K V)ˣ => (u : Module.End K V)) h
  simpa only [Units.val_mul, Representation.asGroupHom_apply] using hv

theorem corrected_pow (φ : MulAut G) (hφ : φ n = n)
    (hJ : ∀ g, (J : Module.End K V) * ρ g * ↑J⁻¹ = ρ (n * φ g * n⁻¹))
    (r : ℕ) (hpower : (J : Module.End K V) ^ r = ρ (n ^ r)) :
    corrected ρ n J ^ r = 1 := by
  have hj : J ^ r = ρ.asGroupHom (n ^ r) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, Representation.asGroupHom_apply] using hpower
  rw [corrected, (source_commute ρ n J φ hφ hJ).symm.inv_left.mul_pow,
    inv_pow, hj, map_pow, inv_mul_cancel]

/-- A source scalar is unchanged when the same semilinear map fixes group operators. -/
theorem corrected_semilinear_return (σ : K →+* K) (S : V →ₛₗ[σ] V) (c : K)
    (hS : ∀ g x, S (ρ g x) = ρ g (S x))
    (hJ : ∀ x, S ((J : Module.End K V) x) = c • (J : Module.End K V) (S x))
    (x : V) :
    S ((corrected ρ n J : Module.End K V) x) =
      c • (corrected ρ n J : Module.End K V) (S x) := by
  rw [corrected_apply, hS, hJ, map_smul, corrected_apply]

end Feit.RepresentationInnerTransportR14
