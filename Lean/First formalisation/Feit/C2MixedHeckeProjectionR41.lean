import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.NoncommRing

/-! Finite polynomial calculations for the same two mixed Hecke eigenvalues.
The actual supported-word basis and the nonzero scalar-corner calculation
are separate applications; no full rational splitting is assumed here. -/
noncomputable section
namespace Feit.C2MixedHeckeProjectionR41

variable {K E : Type*} [Field K] [Ring E] [Algebra K E]

def spectral (q : K) (T : E) : E := (q + 1)⁻¹ • (T + 1)

theorem spectral_mul_generator (q : K) (T : E)
    (hT : T * T = (q - 1) • T + q • (1 : E)) :
    spectral q T * T = q • spectral q T := by
  have h : (T + 1) * T = q • (T + 1) := by
    rw [add_mul, one_mul, hT]
    simp only [sub_smul, one_smul, smul_add]
    abel
  simp only [spectral, smul_mul_assoc, h, smul_smul]
  rw [mul_comm (q + 1)⁻¹ q]

theorem spectral_idempotent (q : K) (hq : q + 1 ≠ 0) (T : E)
    (hT : T * T = (q - 1) • T + q • (1 : E)) :
    IsIdempotentElem (spectral q T) := by
  change spectral q T * spectral q T = spectral q T
  calc
    spectral q T * spectral q T = (q + 1)⁻¹ • (spectral q T * (T + 1)) :=
      mul_smul_comm _ _ _
    _ = (q + 1)⁻¹ • (q • spectral q T + spectral q T) := by
      rw [mul_add, mul_one, spectral_mul_generator q T hT]
    _ = ((q + 1)⁻¹ * (q + 1)) • spectral q T := by
      rw [← smul_smul, add_smul, one_smul]
    _ = spectral q T := by rw [inv_mul_cancel₀ hq, one_smul]

theorem spectral_commute (q : K) (T₁ T₂ : E) (h : Commute T₁ T₂) :
    Commute (spectral q T₁) (spectral q T₂) := by
  change spectral q T₁ * spectral q T₂ = spectral q T₂ * spectral q T₁
  simp only [spectral, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  calc
    (T₁ + 1) * (T₂ + 1) = T₁ * T₂ + T₁ + T₂ + 1 := by noncomm_ring
    _ = T₂ * T₁ + T₂ + T₁ + 1 := by rw [h.eq]; abel
    _ = (T₂ + 1) * (T₁ + 1) := by noncomm_ring

theorem spectral_swap (q : K) (T₁ T₂ C : E) (h : C * T₁ = T₂ * C) :
    C * spectral q T₁ = spectral q T₂ * C := by
  simp only [spectral, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, h]

theorem generator_spectral_commute (q : K) (T₁ T₂ : E) (h : Commute T₁ T₂) :
    Commute T₁ (spectral q T₂) := by
  change T₁ * spectral q T₂ = spectral q T₂ * T₁
  simp only [spectral, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, h.eq]

def mixed (q : K) (T₁ T₂ : E) : E :=
  spectral q T₁ * (1 - spectral q T₂)

theorem spectral_generator (q : K) (hq : q + 1 ≠ 0) (T : E) :
    T = (q + 1) • spectral q T - 1 := by
  simp only [spectral, smul_smul, mul_inv_cancel₀ hq, one_smul, add_sub_cancel_right]

/-- The coefficient of the supported word T1*T2 is nonzero. -/
theorem mixed_ne_zero (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ : E)
    (b : Module.Basis (Fin 8) K E) (h₀ : b 0 = 1) (h₁ : b 1 = T₁)
    (h₂ : b 2 = T₂) (h₃ : b 3 = T₁ * T₂) : mixed q T₁ T₂ ≠ 0 := by
  have hprod : (T₁ + 1) * (T₂ + 1) = T₁ * T₂ + T₁ + T₂ + 1 := by
    noncomm_ring
  have hexpand : mixed q T₁ T₂ =
      (q + 1)⁻¹ • (T₁ + 1) -
        ((q + 1)⁻¹ * (q + 1)⁻¹) • (T₁ * T₂ + T₁ + T₂ + 1) := by
    simp only [mixed, spectral, mul_sub, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, hprod]
  have hcoef : b.repr (mixed q T₁ T₂) 3 = -((q + 1)⁻¹ * (q + 1)⁻¹) := by
    rw [hexpand]
    rw [← h₃]; simp [← h₁, ← h₂, ← h₀]
  intro hz
  have hn : -((q + 1)⁻¹ * (q + 1)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hq))
  apply hn
  rw [← hcoef, hz]
  simp

theorem mixed_idempotent (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E))
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (hcomm : Commute T₁ T₂) : IsIdempotentElem (mixed q T₁ T₂) := by
  exact IsIdempotentElem.mul_of_commute
    ((Commute.one_right _).sub_right (spectral_commute q T₁ T₂ hcomm))
    (spectral_idempotent q hq T₁ h₁) (spectral_idempotent q hq T₂ h₂).one_sub

theorem first_generator_mixed (q : K) (T₁ T₂ : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E)) :
    T₁ * mixed q T₁ T₂ = q • mixed q T₁ T₂ := by
  rw [mixed, ← mul_assoc, (generator_spectral_commute q T₁ T₁ (.refl T₁)).eq,
    spectral_mul_generator q T₁ h₁, smul_mul_assoc]

theorem second_generator_mixed (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ : E)
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (hcomm : Commute T₁ T₂) : T₂ * mixed q T₁ T₂ = -mixed q T₁ T₂ := by
  let r := spectral q T₂
  have hTr : T₂ * r = q • r :=
    (generator_spectral_commute q T₂ T₂ (.refl T₂)).eq.trans
      (spectral_mul_generator q T₂ h₂)
  have hneg : T₂ * (1 - r) = -(1 - r) := by
    calc
      T₂ * (1 - r) = T₂ - q • r := by rw [mul_sub, mul_one, hTr]
      _ = ((q + 1) • r - 1) - q • r :=
        congrArg (fun t : E => t - q • r) (spectral_generator q hq T₂)
      _ = -(1 - r) := by simp only [add_smul, one_smul]; abel
  change T₂ * (spectral q T₁ * (1 - r)) = -(spectral q T₁ * (1 - r))
  rw [← mul_assoc, (generator_spectral_commute q T₂ T₁ hcomm.symm).eq,
    mul_assoc, hneg, mul_neg]

theorem mixed_swap_compress_zero (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ C : E)
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (hC₁ : C * T₁ = T₂ * C) (hC₂ : C * T₂ = T₁ * C) :
    mixed q T₁ T₂ * C * mixed q T₁ T₂ = 0 := by
  let p := spectral q T₁
  let r := spectral q T₂
  have hr : IsIdempotentElem r := spectral_idempotent q hq T₂ h₂
  have hCp : C * p = r * C := spectral_swap q T₁ T₂ C hC₁
  have hCr : C * r = p * C := spectral_swap q T₂ T₁ C hC₂
  have hCe : C * (p * (1 - r)) = (r * (1 - p)) * C := by
    calc
      C * (p * (1 - r)) = r * (C * (1 - r)) := by rw [← mul_assoc, hCp, mul_assoc]
      _ = r * (C - p * C) := by rw [mul_sub, mul_one, hCr]
      _ = (r * (1 - p)) * C := by noncomm_ring
  change (p * (1 - r)) * C * (p * (1 - r)) = 0
  calc
    (p * (1 - r)) * C * (p * (1 - r)) =
        (p * (1 - r)) * (r * (1 - p)) * C := by rw [mul_assoc, hCe, ← mul_assoc]
    _ = p * ((1 - r) * r) * (1 - p) * C := by simp only [mul_assoc]
    _ = 0 := by rw [hr.one_sub_mul_self]; simp

/-- The eight actual supported words span the algebra, so every compression
is scalar. This does not split the two equal-eigenvalue components. -/
theorem mixed_compression (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ C : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E))
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (hcomm : Commute T₁ T₂)
    (hC₁ : C * T₁ = T₂ * C) (hC₂ : C * T₂ = T₁ * C)
    (hspan : ∀ a : E, ∃ k : Fin 8 → K,
      a = k 0 • (1 : E) + k 1 • T₁ + k 2 • T₂ + k 3 • (T₁ * T₂) +
        k 4 • C + k 5 • (C * T₁) + k 6 • (C * T₂) + k 7 • (C * T₁ * T₂)) :
    ∀ a : E, ∃ s : K, mixed q T₁ T₂ * a * mixed q T₁ T₂ = s • mixed q T₁ T₂ := by
  intro a
  obtain ⟨k, rfl⟩ := hspan a
  have he := (mixed_idempotent q hq T₁ T₂ h₁ h₂ hcomm).eq
  have hleft₁ := first_generator_mixed q T₁ T₂ h₁
  have hleft₂ := second_generator_mixed q hq T₁ T₂ h₂ hcomm
  have hzero : mixed q T₁ T₂ * (C * mixed q T₁ T₂) = 0 := by
    simpa only [mul_assoc] using mixed_swap_compress_zero q hq T₁ T₂ C h₂ hC₁ hC₂
  refine ⟨k 0 + k 1 * q - k 2 - k 3 * q, ?_⟩
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    hleft₁, hleft₂, mul_one, one_mul, mul_neg, neg_mul, he, hzero,
    mul_zero, zero_mul, smul_zero, add_zero]
  simp only [smul_smul, smul_neg, add_smul, sub_smul, smul_zero, neg_zero, add_zero, zero_add]
  abel

end Feit.C2MixedHeckeProjectionR41
