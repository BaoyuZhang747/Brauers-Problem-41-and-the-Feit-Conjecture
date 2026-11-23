import Feit.HeckeTwoCellScalarR16

/-! Two positive rational parameters greater than one are forced to agree
when their normalized operators lie on the same nontrivial support line.
The alternative scalar would make the parameters reciprocal. -/
noncomputable section
namespace Feit.HeckePositiveParameterUniquenessR16

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

theorem scalar_and_parameter (T : A) (hind : LinearIndependent K ![T, (1 : A)])
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) (c : K)
    (ht : T * T = ((q₂ : K) - 1) • T + (q₂ : K) • (1 : A))
    (hc : (c • T) * (c • T) = ((q₁ : K) - 1) • (c • T) +
      (q₁ : K) • (1 : A)) : c = 1 ∧ q₁ = q₂ := by
  have h : (c * c) • (T * T) = (((q₁ : K) - 1) * c) • T +
      (q₁ : K) • (1 : A) := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul] using hc
  rw [ht, smul_add, smul_smul, smul_smul] at h
  obtain ⟨h1, h0⟩ := hind.eq_of_pair h
  have hq₁K : (q₁ : K) ≠ 0 := Rat.cast_ne_zero.mpr (lt_trans zero_lt_one hq₁).ne'
  have hc0 : c ≠ 0 := by
    intro hz
    apply hq₁K
    simpa only [hz, zero_mul] using h0.symm
  have hlin : c * ((q₂ : K) - 1) = (q₁ : K) - 1 := by
    apply mul_left_cancel₀ hc0
    calc
      c * (c * ((q₂ : K) - 1)) = (c * c) * ((q₂ : K) - 1) := by ring
      _ = ((q₁ : K) - 1) * c := h1
      _ = c * ((q₁ : K) - 1) := by ring
  have hfactor : (c - 1) * (c * (q₂ : K) + 1) = 0 := by
    calc
      _ = (c * c) * (q₂ : K) - c * ((q₂ : K) - 1) - 1 := by ring
      _ = 0 := by rw [h0, hlin]; ring
  have hc1 : c = 1 := by
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · exact sub_eq_zero.mp hzero
    · have hneg : c * (q₂ : K) = -1 := eq_neg_of_add_eq_zero_left hzero
      have hprod : (q₁ : K) * (q₂ : K) = 1 := by
        calc
          _ = (c * (q₂ : K)) * (c * (q₂ : K)) := by rw [← h0]; ring
          _ = 1 := by rw [hneg]; ring
      have hrat : q₁ * q₂ = 1 := Rat.cast_injective (α := K)
        (by simpa only [Rat.cast_mul, Rat.cast_one] using hprod)
      have hgt : 1 < q₁ * q₂ := lt_trans hq₂
        (by simpa only [one_mul] using
          mul_lt_mul_of_pos_right hq₁ (lt_trans zero_lt_one hq₂))
      exact False.elim ((ne_of_gt hgt) hrat)
  refine ⟨hc1, Rat.cast_injective (α := K) ?_⟩
  simpa only [hc1, one_mul] using h0.symm

theorem transported_eq (f : A →ₐ[K] A) (S T : A)
    (hind : LinearIndependent K ![T, (1 : A)])
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hs : S * S = ((q₁ : K) - 1) • S + (q₁ : K) • (1 : A))
    (ht : T * T = ((q₂ : K) - 1) • T + (q₂ : K) • (1 : A))
    (hline : ∃ c : K, f S = c • T) : f S = T ∧ q₁ = q₂ := by
  obtain ⟨c, hc⟩ := hline
  have h := congrArg f hs
  simp only [map_mul, map_add, map_smul, map_one, hc] at h
  obtain ⟨hc1, hq⟩ := scalar_and_parameter T hind q₁ q₂ hq₁ hq₂ c ht h
  exact ⟨by simpa only [hc1, one_smul] using hc, hq⟩

end Feit.HeckePositiveParameterUniquenessR16
