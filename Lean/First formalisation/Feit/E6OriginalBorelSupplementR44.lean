import Feit.SkewFixedPoints

/-! The literal fixed-point factorisation in e6:involution Step 1.
The central isogeny, its kernel inside the same connected inverse-image
torus, and Lang surjectivity on that torus are precise cited inputs.
The factorisation by S and the fixed torus DOWNSTAIRS, q(T) intersect
the Fbar-fixed group, is derived. The correcting t upstairs need not be
F-fixed, so this is not the image of T^F. No complement is assumed.
Only surjectivity and the kernel containment are needed from centrality.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalBorelSupplementR44
open SkewFixedPoints
variable {G D : Type*} [Group G] [Group D]

/-- Correct an arbitrary lift by Lang on the same inverse-image torus. -/
theorem fixed_factor (q : G →* D) (F : G →* G) (Fbar : D →* D)
    (hq : Function.Surjective q) (hcomm : ∀ x, q (F x) = Fbar (q x))
    (T : Subgroup G) (hker : q.ker ≤ T)
    (hLang : ∀ c ∈ T, ∃ t ∈ T, t⁻¹ * F t = c)
    (d : D) (hd : Fbar d = d) :
    ∃ y t : G, F y = y ∧ t ∈ T ∧ Fbar (q t) = q t ∧ q y * q t = d := by
  obtain ⟨x, hx⟩ := hq d
  have hc : q (x⁻¹ * F x) = 1 := by
    simp only [map_mul, map_inv, hcomm, hx, hd, inv_mul_cancel]
  obtain ⟨t, ht, htc⟩ := hLang (x⁻¹ * F x) (hker hc)
  have htx : F x = x * (t⁻¹ * F t) := by
    rw [htc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hqt : Fbar (q t) = q t := by
    have h := congrArg q htc
    rw [hc, map_mul, map_inv, hcomm] at h
    exact (inv_mul_eq_one.mp h).symm
  refine ⟨x * t⁻¹, t, ?_, ht, hqt, ?_⟩
  · simp only [map_mul, map_inv, htx]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  · simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one, hx]

/-- The original finite fixed group, with S the fixed simply-connected image
and B containing the original fixed torus. Both identifications remain explicit. -/
theorem original_cover (q : G →* D) (F : G →* G) (Fbar : D →* D)
    (hq : Function.Surjective q) (hcomm : ∀ x, q (F x) = Fbar (q x))
    (T : Subgroup G) (hker : q.ker ≤ T)
    (hLang : ∀ c ∈ T, ∃ t ∈ T, t⁻¹ * F t = c)
    (S B : Subgroup (fixedSubgroup Fbar))
    (hS : ∀ (y : G) (hy : F y = y),
      (⟨q y, by change Fbar (q y) = q y; rw [← hcomm, hy]⟩ : fixedSubgroup Fbar) ∈ S)
    (hB : ∀ (t : G), t ∈ T → ∀ (ht : Fbar (q t) = q t),
      (⟨q t, ht⟩ : fixedSubgroup Fbar) ∈ B) :
    ∀ d : fixedSubgroup Fbar, ∃ s ∈ S, ∃ b ∈ B, s * b = d := by
  intro d
  obtain ⟨y, t, hy, ht, hfixed, hprod⟩ :=
    fixed_factor q F Fbar hq hcomm T hker hLang d.val d.property
  let sy : fixedSubgroup Fbar :=
    ⟨q y, by change Fbar (q y) = q y; rw [← hcomm, hy]⟩
  let bt : fixedSubgroup Fbar := ⟨q t, hfixed⟩
  refine ⟨sy, hS y hy, bt, hB t ht hfixed, ?_⟩
  exact Subtype.ext hprod

end Feit.E6OriginalBorelSupplementR44
