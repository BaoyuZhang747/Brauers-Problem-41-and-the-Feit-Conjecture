import Feit.C2MixedHeckeProjectionR41

/-! The two third-generator sectors of the same mixed projection.  Nonzero
coefficients and scalar compression use the actual sixteen supported words. -/
noncomputable section
namespace Feit.C3MixedHeckeProjectionR41
open C2MixedHeckeProjectionR41

variable {K E : Type*} [Field K] [Ring E] [Algebra K E]

def third (q : K) (T : E) (plus : Bool) : E :=
  if plus then spectral q T else 1 - spectral q T

def sector (q : K) (T₁ T₂ T₃ : E) (plus : Bool) : E :=
  mixed q T₁ T₂ * third q T₃ plus

theorem third_idempotent (q : K) (hq : q + 1 ≠ 0) (T : E)
    (hT : T * T = (q - 1) • T + q • (1 : E)) (plus : Bool) :
    IsIdempotentElem (third q T plus) := by
  cases plus
  · exact (spectral_idempotent q hq T hT).one_sub
  · exact spectral_idempotent q hq T hT

theorem generator_third (q : K) (hq : q + 1 ≠ 0) (T : E)
    (hT : T * T = (q - 1) • T + q • (1 : E)) (plus : Bool) :
    T * third q T plus = (if plus then q else -1) • third q T plus := by
  have hTp : T * spectral q T = q • spectral q T :=
    (generator_spectral_commute q T T (.refl T)).eq.trans
      (spectral_mul_generator q T hT)
  cases plus
  · change T * (1 - spectral q T) = (-1 : K) • (1 - spectral q T)
    calc
      T * (1 - spectral q T) = T - q • spectral q T := by rw [mul_sub, mul_one, hTp]
      _ = ((q + 1) • spectral q T - 1) - q • spectral q T :=
        congrArg (fun t : E => t - q • spectral q T) (spectral_generator q hq T)
      _ = (-1 : K) • (1 - spectral q T) := by
        simp only [add_smul, one_smul, neg_one_smul]
        abel
  · exact hTp

theorem mixed_third_commute (q : K) (T₁ T₂ T₃ : E)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (plus : Bool) :
    Commute (mixed q T₁ T₂) (third q T₃ plus) := by
  have hp : Commute (mixed q T₁ T₂) (spectral q T₃) :=
    (spectral_commute q T₁ T₃ h₁₃).mul_left
      ((Commute.one_left _).sub_left (spectral_commute q T₂ T₃ h₂₃))
  cases plus
  · exact (Commute.one_right _).sub_right hp
  · exact hp

theorem third_generator_mixed_commute (q : K) (T₁ T₂ T₃ : E)
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) :
    Commute T₃ (mixed q T₁ T₂) := by
  exact (generator_spectral_commute q T₃ T₁ h₁₃.symm).mul_right
    ((Commute.one_right _).sub_right (generator_spectral_commute q T₃ T₂ h₂₃.symm))

theorem sector_idempotent (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E))
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (h₃ : T₃ * T₃ = (q - 1) • T₃ + q • (1 : E))
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (plus : Bool) : IsIdempotentElem (sector q T₁ T₂ T₃ plus) := by
  exact IsIdempotentElem.mul_of_commute (mixed_third_commute q T₁ T₂ T₃ h₁₃ h₂₃ plus)
    (mixed_idempotent q hq T₁ T₂ h₁ h₂ h₁₂) (third_idempotent q hq T₃ h₃ plus)

theorem first_generator_sector (q : K) (T₁ T₂ T₃ : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E)) (plus : Bool) :
    T₁ * sector q T₁ T₂ T₃ plus = q • sector q T₁ T₂ T₃ plus := by
  rw [sector, ← mul_assoc, first_generator_mixed q T₁ T₂ h₁, smul_mul_assoc]

theorem second_generator_sector (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ : E)
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (h₁₂ : Commute T₁ T₂) (plus : Bool) :
    T₂ * sector q T₁ T₂ T₃ plus = -sector q T₁ T₂ T₃ plus := by
  rw [sector, ← mul_assoc, second_generator_mixed q hq T₁ T₂ h₂ h₁₂, neg_mul]

theorem third_generator_sector (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ : E)
    (h₃ : T₃ * T₃ = (q - 1) • T₃ + q • (1 : E))
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃) (plus : Bool) :
    T₃ * sector q T₁ T₂ T₃ plus =
      (if plus then q else -1) • sector q T₁ T₂ T₃ plus := by
  rw [sector, ← mul_assoc, (third_generator_mixed_commute q T₁ T₂ T₃ h₁₃ h₂₃).eq,
    mul_assoc, generator_third q hq T₃ h₃ plus, mul_smul_comm]

theorem sector_swap_compress_zero (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ C : E)
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hC₁ : C * T₁ = T₂ * C) (hC₂ : C * T₂ = T₁ * C) (plus : Bool) :
    sector q T₁ T₂ T₃ plus * C * sector q T₁ T₂ T₃ plus = 0 := by
  let e := mixed q T₁ T₂
  let r := third q T₃ plus
  have hcomm : e * r = r * e := (mixed_third_commute q T₁ T₂ T₃ h₁₃ h₂₃ plus).eq
  have hz : e * C * e = 0 := mixed_swap_compress_zero q hq T₁ T₂ C h₂ hC₁ hC₂
  change (e * r) * C * (e * r) = 0
  calc
    (e * r) * C * (e * r) = (r * e) * C * (e * r) :=
      congrArg (fun x : E => x * C * (e * r)) hcomm
    _ = r * (e * C * e) * r := by simp only [mul_assoc]
    _ = 0 := by rw [hz]; simp

theorem sector_ne_zero (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ : E)
    (b : Module.Basis (Fin 16) K E) (h₀ : b 0 = 1) (h₁ : b 1 = T₁)
    (h₂ : b 2 = T₂) (h₃ : b 3 = T₁ * T₂) (h₈ : b 8 = T₃)
    (h₉ : b 9 = T₁ * T₃) (h₁₀ : b 10 = T₂ * T₃)
    (h₁₁ : b 11 = T₁ * T₂ * T₃) (plus : Bool) :
    sector q T₁ T₂ T₃ plus ≠ 0 := by
  let r := (q + 1)⁻¹
  have hexpand : mixed q T₁ T₂ =
      r • (T₁ + 1) - (r * r) • (T₁ * T₂ + T₁ + T₂ + 1) := by
    have hp : (T₁ + 1) * (T₂ + 1) = T₁ * T₂ + T₁ + T₂ + 1 := by noncomm_ring
    simp only [mixed, spectral, mul_sub, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, hp, r]
  have hcoef : b.repr (mixed q T₁ T₂) 11 = 0 := by
    rw [hexpand]
    rw [← h₃]; simp [← h₂, ← h₁, ← h₀]
  have hprod : b.repr (mixed q T₁ T₂ * spectral q T₃) 11 = -(r * r * r) := by
    rw [hexpand]
    simp only [spectral, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, one_mul, mul_one]
    rw [← h₁₁, ← h₁₀, ← h₉, ← h₃]; simp [← h₈, ← h₂, ← h₁, ← h₀, r, mul_assoc]
  have htop : b.repr (sector q T₁ T₂ T₃ plus) 11 =
      if plus then -(r * r * r) else r * r * r := by
    cases plus <;> simp [sector, third, mul_sub, mul_one, hcoef, hprod]
  have hn : r * r * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hq) (inv_ne_zero hq)) (inv_ne_zero hq)
  intro hz
  have ht := htop
  rw [hz] at ht
  cases plus
  · exact hn (by simpa using ht.symm)
  · exact (neg_ne_zero.mpr hn) (by simpa using ht.symm)

theorem sector_compression (q : K) (hq : q + 1 ≠ 0) (T₁ T₂ T₃ C : E)
    (h₁ : T₁ * T₁ = (q - 1) • T₁ + q • (1 : E))
    (h₂ : T₂ * T₂ = (q - 1) • T₂ + q • (1 : E))
    (h₃ : T₃ * T₃ = (q - 1) • T₃ + q • (1 : E))
    (h₁₂ : Commute T₁ T₂) (h₁₃ : Commute T₁ T₃) (h₂₃ : Commute T₂ T₃)
    (hC₁ : C * T₁ = T₂ * C) (hC₂ : C * T₂ = T₁ * C)
    (hspan : ∀ a : E, ∃ k : Fin 16 → K,
      a = k 0 • (1 : E) + k 1 • T₁ + k 2 • T₂ + k 3 • (T₁ * T₂) +
        k 4 • C + k 5 • (C * T₁) + k 6 • (C * T₂) + k 7 • (C * T₁ * T₂) +
        k 8 • T₃ + k 9 • (T₁ * T₃) + k 10 • (T₂ * T₃) + k 11 • (T₁ * T₂ * T₃) +
        k 12 • (C * T₃) + k 13 • (C * T₁ * T₃) + k 14 • (C * T₂ * T₃) +
        k 15 • (C * T₁ * T₂ * T₃)) (plus : Bool) :
    ∀ a : E, ∃ s : K, sector q T₁ T₂ T₃ plus * a * sector q T₁ T₂ T₃ plus =
      s • sector q T₁ T₂ T₃ plus := by
  intro a
  obtain ⟨k, rfl⟩ := hspan a
  let z : K := if plus then q else -1
  have he := (sector_idempotent q hq T₁ T₂ T₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ plus).eq
  have hleft₁ := first_generator_sector q T₁ T₂ T₃ h₁ plus
  have hleft₂ := second_generator_sector q hq T₁ T₂ T₃ h₂ h₁₂ plus
  have hleft₃ : T₃ * sector q T₁ T₂ T₃ plus = z • sector q T₁ T₂ T₃ plus :=
    third_generator_sector q hq T₁ T₂ T₃ h₃ h₁₃ h₂₃ plus
  have hzero : sector q T₁ T₂ T₃ plus * (C * sector q T₁ T₂ T₃ plus) = 0 := by
    simpa only [mul_assoc] using
      sector_swap_compress_zero q hq T₁ T₂ T₃ C h₂ h₁₃ h₂₃ hC₁ hC₂ plus
  refine ⟨k 0 + k 1 * q - k 2 - k 3 * q +
    k 8 * z + k 9 * (z * q) - k 10 * z - k 11 * (z * q), ?_⟩
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    hleft₁, hleft₂, hleft₃, mul_one, one_mul, mul_neg, neg_mul, he, hzero,
    mul_zero, zero_mul, smul_zero, add_zero]
  simp only [smul_smul, smul_neg, add_smul, sub_smul, smul_zero, neg_zero, add_zero, zero_add]
  abel

end Feit.C3MixedHeckeProjectionR41
